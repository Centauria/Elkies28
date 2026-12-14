import K28UniformCSRPrincipalRelations
import KrylovData.Tables.ResidualRow
import K28CertifiedRowKernel
import K28Audit.AxiomCheck

/-!
# Four literal residual-row localized matrix relations (slots 37--40)

Only source rows 125816, 31132, 94637 and 111209 are treated, at certified
positions 83455, 83456, 83457 and 83458 respectively.  Each source is the actual
value decoded from its literal packed `KrylovData.residualRow` slot.  The proofs
use actual rawData/ofDatum entries and finite RootCert families.  Coefficients
are grouped by `finiteExponents`; each concrete selected actual-prime family is
proved injective from its own pairwise-distinct rational-prime absNorms.  There
is no retained-coordinate family, global raw-prime injectivity, family
quantification, generation or rank statement here.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28ResidualRowBatchFive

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

namespace Source125816

/-- Producer values rebuilt from RelationInput.txt line 125817. -/
private def row125816A : ℤ := 12503392837126
private def row125816B : ℤ := 3
private theorem row125816hab : row125816A ≠ 0 ∨ row125816B ≠ 0 :=
  Or.inr (by decide : row125816B ≠ 0)

/-- Exact 21-entry signed-field encoding of actual source row 125816. -/
private def row125816Entries : List Entry :=
  [(0,2), (1,21), (6,7), (7,2), (8,5), (9,3), (10,5), (11,2), (12,5), (13,3), (56,2), (317,2),
    (2700,2), (3480,2), (6519,2), (8046,2), (16247,2), (32300,2), (36153,2), (36356,2), (54648,2)]

/-- Original raw coordinates of the 11 selected root certificates. -/
def row125816RawCoord : Fin 11 → Fin 92945 :=
  ![56, 317, 2700, 3480, 6519, 8046, 16247, 32300, 36153, 36356, 54648]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row125816Datum : Fin 11 → Datum :=
  ![Elkies28.K28R000.datum041, Elkies28.K28R001.datum102, Elkies28.K28R013.datum085,
    Elkies28.K28R017.datum065, Elkies28.K28R032.datum102, Elkies28.K28R040.datum029,
    Elkies28.K28R081.datum030, Elkies28.K28Q037.datum083, Elkies28.K28Q046.datum336,
    Elkies28.K28Q047.datum139, Elkies28.K28Z007.datum231]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row125816RationalPrime : Fin 11 → ℕ :=
  ![251, 2083, 24337, 33037, 65699, 81707, 177893, 380837, 430453, 433117, 676967]

/-- Exact absolute ideal norm; the algebraic norm below retains sign -1. -/
private def row125816NormNat : ℕ :=
  2^21 * 5^7 * 7^4 * 11^2 * 13^4 * 17^5 * 19^2 *
    251^1 * 2083^1 * 24337^1 * 33037^1 * 65699^1 * 81707^1 * 177893^1 *
    380837^1 * 430453^1 * 433117^1 * 676967^1

private def row125816Integral : 𝓞 K28Cubic.K :=
  (((row125816A * K28Cubic.c1 - row125816B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row125816B : 𝓞 K28Cubic.K) * theta

private theorem row125816Integral_eq_scaled :
    row125816Integral = Elkies28.K28RowSixteen.scaledRaw row125816A row125816B := rfl

private theorem row125816norm_algebraic :
    Algebra.norm ℤ row125816Integral = -(row125816NormNat : ℤ) := by
  rw [row125816Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row125816A, row125816B, row125816NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row125816norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row125816A row125816B) = -(row125816NormNat : ℤ) := by
  rw [← row125816Integral_eq_scaled]
  exact row125816norm_algebraic

private theorem row125816absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row125816A row125816B}).absNorm =
      row125816NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row125816Integral_eq_scaled, row125816norm_algebraic]
  simp

private theorem row125816datum_rawColumn (j : Fin 11) :
    (row125816Datum j).rawColumn = (row125816RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row125816datum_hcol (j : Fin 11) : (row125816Datum j).rawColumn < 92945 := by
  rw [row125816datum_rawColumn]
  exact (row125816RawCoord j).isLt

private def row125816cert (j : Fin 11) : RootCert :=
  certOfDatum (row125816Datum j) (row125816datum_hcol j)

private theorem row125816cert_original (j : Fin 11) :
    (row125816cert j).original = row125816RawCoord j := by
  apply Fin.ext
  exact row125816datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row125816rawData_at (j : Fin 11) :
    rawData.get (Fin.cast rawData_length.symm (row125816RawCoord j)) =
      K28Column.ofDatum (row125816Datum j) := by
  fin_cases j <;> rfl

private theorem row125816rawPrime_eq (j : Fin 11) :
    rawPrime (row125816RawCoord j) = (row125816Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row125816RawCoord j))).prime = _
  rw [row125816rawData_at]
  rfl

private theorem row125816hprime (j : Fin 11) :
    rawPrime (row125816cert j).original = primeOfCert (row125816cert j) := by
  rw [row125816cert_original, row125816rawPrime_eq]
  exact (primeOfCert_certOfDatum (row125816Datum j) (row125816datum_hcol j)).symm

private theorem row125816datum_prime (j : Fin 11) :
    (row125816Datum j).rationalPrime = row125816RationalPrime j := by
  fin_cases j <;> rfl

private theorem row125816cert_p (j : Fin 11) :
    (row125816cert j).p = row125816RationalPrime j := row125816datum_prime j

private theorem row125816hb (j : Fin 11) : ¬((row125816cert j).p : ℤ) ∣ row125816B := by
  rw [row125816cert_p]
  fin_cases j <;> norm_num [row125816B, row125816RationalPrime]

private theorem row125816hr (j : Fin 11) :
    (row125816A : ZMod (row125816cert j).p) + (row125816B : ZMod (row125816cert j).p) * (row125816cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row125816cert, row125816Datum, certOfDatum, row125816A, row125816B] <;> decide +kernel

private theorem row125816datum_norm_dvd (j : Fin 11) : (row125816Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row125816A row125816B)).natAbs := by
  rw [row125816norm_scaled, row125816datum_prime j]
  fin_cases j <;> norm_num [row125816NormNat, row125816RationalPrime]

private theorem row125816datum_hb (j : Fin 11) :
    ¬((row125816Datum j).rationalPrime : ℤ) ∣ row125816B := row125816hb j

private theorem row125816datum_hr (j : Fin 11) :
    (row125816A : ZMod (row125816Datum j).rationalPrime) +
      (row125816B : ZMod (row125816Datum j).rationalPrime) *
        ((row125816Datum j).rawRoot : ZMod (row125816Datum j).rationalPrime) = 0 := row125816hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row125816datum_mem (j : Fin 11) :
    Elkies28.K28RowSixteen.scaledRaw row125816A row125816B ∈
      (row125816Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row125816A row125816B row125816hab
    (row125816Datum j) (row125816datum_hcol j) (row125816datum_hb j) (row125816datum_hr j) (row125816datum_norm_dvd j)

private def row125816Exponent : Fin 11 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row125816raw_at_cert (j : Fin 11) :
    rawPrincipalExponents row125816A row125816B row125816hab (primeOfCert (row125816cert j)) = row125816Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row125816A row125816B row125816hab (row125816cert j)
    (row125816hb j) (row125816hr j) (row125816Exponent j)
  · rw [row125816cert_p, row125816norm_scaled]
    fin_cases j <;> norm_num [row125816NormNat, row125816RationalPrime, row125816Exponent]
  · rw [row125816cert_p, row125816norm_scaled]
    fin_cases j <;> norm_num [row125816NormNat, row125816RationalPrime, row125816Exponent]

private theorem row125816RawCoord_injective : Function.Injective row125816RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row125816RawCoord] at hv <;> rfl

private theorem row125816hcoord : Function.Injective (fun j => (row125816cert j).original) := by
  intro j l h
  apply row125816RawCoord_injective
  rw [← row125816cert_original j, ← row125816cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row125816RationalPrime_injective : Function.Injective row125816RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row125816RationalPrime] at h <;> rfl

private theorem row125816selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row125816cert j)) := by
  intro j l h
  apply row125816RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row125816cert_p] using ha

private theorem row125816cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row125816NormNat) :
    SmallNine p ∨ ∃ j, p = (row125816cert j).p := by
  have hfactor : p = 2 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 251 ∨
      p = 2083 ∨
      p = 24337 ∨
      p = 33037 ∨
      p = 65699 ∨
      p = 81707 ∨
      p = 177893 ∨
      p = 380837 ∨
      p = 430453 ∨
      p = 433117 ∨
      p = 676967 := by
    simpa only [
      row125816NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 7) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 5) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 251) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 2083) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 24337) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 33037) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 65699) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 81707) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 177893) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 380837) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 430453) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 433117) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 676967) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 251),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2083),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 24337),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 33037),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 65699),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 81707),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 177893),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 380837),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 430453),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 433117),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 676967), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row125816cert_p]; norm_num [row125816RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row125816cert_p]; norm_num [row125816RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row125816cert_p]; norm_num [row125816RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row125816cert_p]; norm_num [row125816RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row125816cert_p]; norm_num [row125816RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row125816cert_p]; norm_num [row125816RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row125816cert_p]; norm_num [row125816RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row125816cert_p]; norm_num [row125816RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row125816cert_p]; norm_num [row125816RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row125816cert_p]; norm_num [row125816RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row125816cert_p]; norm_num [row125816RationalPrime]⟩

private theorem row125816decode :
    decode 131072 32 (FullData.rowCode 125816) = row125816Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row125816parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row125816cert j))) :
    (rawPrincipalExponents row125816A row125816B row125816hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row125816cert j))
        (fun j => lookup row125816Entries (row125816cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row125816raw_at_cert, finiteExponents_apply_of_injective row125816selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row125816Bad : Fin 10 → Fin 92945 :=
  ![0, 1, 6, 7, 8, 9, 10, 11, 12, 13]
private def row125816BadPrime : Fin 10 → ℕ :=
  ![2, 2, 5, 5, 7, 11, 13, 17, 17, 19]

private theorem row125816Bad_certified (j : Fin 10) :
    (row125816BadPrime j).Prime ∧ below (rawPrime (row125816Bad j)) = row125816BadPrime j ∧
      SmallNine (row125816BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row125816BadPrime], ?_, by norm_num [row125816BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row125816Entries_bound : ∀ e ∈ row125816Entries, e.1 < 92945 := by
  decide +kernel

private theorem row125816Entries_support : ∀ e ∈ row125816Entries,
    (∃ j, e.1 = (row125816RawCoord j).val) ∨ (∃ j, e.1 = (row125816Bad j).val) := by
  intro e he
  simp only [row125816Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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

private theorem row125816small (c : Fin 92945)
    (hc : lookup row125816Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row125816cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row125816Entries row125816RawCoord row125816Bad row125816BadPrime
    row125816Bad_certified row125816Entries_bound row125816Entries_support c hc
  simpa only [row125816cert_original] using hout

/-- Actual localized matrix relation for source row 125816 at residual slot 37. -/
theorem localizedResidualRow125816 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (125816 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row125816A row125816B row125816hab row125816NormNat row125816absNorm_scaled row125816cert row125816hprime row125816hcoord
    row125816hb row125816hr row125816cover (125816 : Fin 149155) row125816Entries row125816decode row125816parity row125816small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 37. -/
theorem certifiedRow_83455 : certifiedRow (83455 : Fin 92618) = (125816 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 37 = 125816
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83455. -/
theorem localizedResidualRow125816_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83455 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83455]
  exact localizedResidualRow125816 χ

assert_axioms_only localizedResidualRow125816
assert_axioms_only certifiedRow_83455
assert_axioms_only localizedResidualRow125816_at_certifiedIndex

#print sig localizedResidualRow125816
#print sig certifiedRow_83455
#print sig localizedResidualRow125816_at_certifiedIndex
#print axioms localizedResidualRow125816
#print axioms certifiedRow_83455
#print axioms localizedResidualRow125816_at_certifiedIndex

end Source125816

namespace Source31132

/-- Producer values rebuilt from RelationInput.txt line 31133. -/
private def row31132A : ℤ := -7044969322315
private def row31132B : ℤ := 4
private theorem row31132hab : row31132A ≠ 0 ∨ row31132B ≠ 0 :=
  Or.inr (by decide : row31132B ≠ 0)

/-- Exact 20-entry signed-field encoding of actual source row 31132. -/
private def row31132Entries : List Entry :=
  [(1,17), (2,2), (6,7), (8,5), (9,3), (10,5), (12,5), (13,3), (16,2), (314,2), (495,2), (2167,2),
    (2184,2), (3599,2), (4774,2), (6471,2), (24190,2), (26962,2), (29089,2), (71122,2)]

/-- Original raw coordinates of the 12 selected root certificates. -/
def row31132RawCoord : Fin 12 → Fin 92945 :=
  ![16, 314, 495, 2167, 2184, 3599, 4774, 6471, 24190, 26962, 29089, 71122]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row31132Datum : Fin 12 → Datum :=
  ![Elkies28.K28R000.datum001, Elkies28.K28R001.datum099, Elkies28.K28R002.datum080,
    Elkies28.K28R010.datum152, Elkies28.K28R010.datum169, Elkies28.K28R017.datum184,
    Elkies28.K28R023.datum159, Elkies28.K28R032.datum054, Elkies28.K28Q016.datum373,
    Elkies28.K28Q023.datum345, Elkies28.K28Q029.datum072, Elkies28.K28Z023.datum705]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row31132RationalPrime : Fin 12 → ℕ :=
  ![31, 2029, 3631, 19081, 19259, 34217, 47093, 65141, 276707, 312253, 338851, 899693]

/-- Exact absolute ideal norm; the algebraic norm below retains sign 1. -/
private def row31132NormNat : ℕ :=
  2^22 * 3^1 * 5^6 * 7^4 * 11^2 * 13^4 * 17^4 *
    19^2 * 31^1 * 2029^1 * 3631^1 * 19081^1 * 19259^1 * 34217^1 *
    47093^1 * 65141^1 * 276707^1 * 312253^1 * 338851^1 * 899693^1

private def row31132Integral : 𝓞 K28Cubic.K :=
  (((row31132A * K28Cubic.c1 - row31132B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row31132B : 𝓞 K28Cubic.K) * theta

private theorem row31132Integral_eq_scaled :
    row31132Integral = Elkies28.K28RowSixteen.scaledRaw row31132A row31132B := rfl

private theorem row31132norm_algebraic :
    Algebra.norm ℤ row31132Integral = (row31132NormNat : ℤ) := by
  rw [row31132Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row31132A, row31132B, row31132NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row31132norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row31132A row31132B) = (row31132NormNat : ℤ) := by
  rw [← row31132Integral_eq_scaled]
  exact row31132norm_algebraic

private theorem row31132absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row31132A row31132B}).absNorm =
      row31132NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row31132Integral_eq_scaled, row31132norm_algebraic]
  simp

private theorem row31132datum_rawColumn (j : Fin 12) :
    (row31132Datum j).rawColumn = (row31132RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row31132datum_hcol (j : Fin 12) : (row31132Datum j).rawColumn < 92945 := by
  rw [row31132datum_rawColumn]
  exact (row31132RawCoord j).isLt

private def row31132cert (j : Fin 12) : RootCert :=
  certOfDatum (row31132Datum j) (row31132datum_hcol j)

private theorem row31132cert_original (j : Fin 12) :
    (row31132cert j).original = row31132RawCoord j := by
  apply Fin.ext
  exact row31132datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row31132rawData_at (j : Fin 12) :
    rawData.get (Fin.cast rawData_length.symm (row31132RawCoord j)) =
      K28Column.ofDatum (row31132Datum j) := by
  fin_cases j <;> rfl

private theorem row31132rawPrime_eq (j : Fin 12) :
    rawPrime (row31132RawCoord j) = (row31132Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row31132RawCoord j))).prime = _
  rw [row31132rawData_at]
  rfl

private theorem row31132hprime (j : Fin 12) :
    rawPrime (row31132cert j).original = primeOfCert (row31132cert j) := by
  rw [row31132cert_original, row31132rawPrime_eq]
  exact (primeOfCert_certOfDatum (row31132Datum j) (row31132datum_hcol j)).symm

private theorem row31132datum_prime (j : Fin 12) :
    (row31132Datum j).rationalPrime = row31132RationalPrime j := by
  fin_cases j <;> rfl

private theorem row31132cert_p (j : Fin 12) :
    (row31132cert j).p = row31132RationalPrime j := row31132datum_prime j

private theorem row31132hb (j : Fin 12) : ¬((row31132cert j).p : ℤ) ∣ row31132B := by
  rw [row31132cert_p]
  fin_cases j <;> norm_num [row31132B, row31132RationalPrime]

private theorem row31132hr (j : Fin 12) :
    (row31132A : ZMod (row31132cert j).p) + (row31132B : ZMod (row31132cert j).p) * (row31132cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row31132cert, row31132Datum, certOfDatum, row31132A, row31132B] <;> decide +kernel

private theorem row31132datum_norm_dvd (j : Fin 12) : (row31132Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row31132A row31132B)).natAbs := by
  rw [row31132norm_scaled, row31132datum_prime j]
  fin_cases j <;> norm_num [row31132NormNat, row31132RationalPrime]

private theorem row31132datum_hb (j : Fin 12) :
    ¬((row31132Datum j).rationalPrime : ℤ) ∣ row31132B := row31132hb j

private theorem row31132datum_hr (j : Fin 12) :
    (row31132A : ZMod (row31132Datum j).rationalPrime) +
      (row31132B : ZMod (row31132Datum j).rationalPrime) *
        ((row31132Datum j).rawRoot : ZMod (row31132Datum j).rationalPrime) = 0 := row31132hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row31132datum_mem (j : Fin 12) :
    Elkies28.K28RowSixteen.scaledRaw row31132A row31132B ∈
      (row31132Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row31132A row31132B row31132hab
    (row31132Datum j) (row31132datum_hcol j) (row31132datum_hb j) (row31132datum_hr j) (row31132datum_norm_dvd j)

private def row31132Exponent : Fin 12 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row31132raw_at_cert (j : Fin 12) :
    rawPrincipalExponents row31132A row31132B row31132hab (primeOfCert (row31132cert j)) = row31132Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row31132A row31132B row31132hab (row31132cert j)
    (row31132hb j) (row31132hr j) (row31132Exponent j)
  · rw [row31132cert_p, row31132norm_scaled]
    fin_cases j <;> norm_num [row31132NormNat, row31132RationalPrime, row31132Exponent]
  · rw [row31132cert_p, row31132norm_scaled]
    fin_cases j <;> norm_num [row31132NormNat, row31132RationalPrime, row31132Exponent]

private theorem row31132RawCoord_injective : Function.Injective row31132RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row31132RawCoord] at hv <;> rfl

private theorem row31132hcoord : Function.Injective (fun j => (row31132cert j).original) := by
  intro j l h
  apply row31132RawCoord_injective
  rw [← row31132cert_original j, ← row31132cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row31132RationalPrime_injective : Function.Injective row31132RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row31132RationalPrime] at h <;> rfl

private theorem row31132selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row31132cert j)) := by
  intro j l h
  apply row31132RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row31132cert_p] using ha

private theorem row31132cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row31132NormNat) :
    SmallNine p ∨ ∃ j, p = (row31132cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 31 ∨
      p = 2029 ∨
      p = 3631 ∨
      p = 19081 ∨
      p = 19259 ∨
      p = 34217 ∨
      p = 47093 ∨
      p = 65141 ∨
      p = 276707 ∨
      p = 312253 ∨
      p = 338851 ∨
      p = 899693 := by
    simpa only [
      row31132NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 22) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 6) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 31) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 2029) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3631) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19081) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19259) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 34217) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 47093) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 65141) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 276707) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 312253) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 338851) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 899693) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 31),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2029),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3631),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19081),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19259),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 34217),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 47093),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 65141),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 276707),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 312253),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 338851),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 899693), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row31132cert_p]; norm_num [row31132RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row31132cert_p]; norm_num [row31132RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row31132cert_p]; norm_num [row31132RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row31132cert_p]; norm_num [row31132RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row31132cert_p]; norm_num [row31132RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row31132cert_p]; norm_num [row31132RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row31132cert_p]; norm_num [row31132RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row31132cert_p]; norm_num [row31132RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row31132cert_p]; norm_num [row31132RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row31132cert_p]; norm_num [row31132RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row31132cert_p]; norm_num [row31132RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row31132cert_p]; norm_num [row31132RationalPrime]⟩

private theorem row31132decode :
    decode 131072 32 (FullData.rowCode 31132) = row31132Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row31132parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row31132cert j))) :
    (rawPrincipalExponents row31132A row31132B row31132hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row31132cert j))
        (fun j => lookup row31132Entries (row31132cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row31132raw_at_cert, finiteExponents_apply_of_injective row31132selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row31132Bad : Fin 8 → Fin 92945 :=
  ![1, 2, 6, 8, 9, 10, 12, 13]
private def row31132BadPrime : Fin 8 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19]

private theorem row31132Bad_certified (j : Fin 8) :
    (row31132BadPrime j).Prime ∧ below (rawPrime (row31132Bad j)) = row31132BadPrime j ∧
      SmallNine (row31132BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row31132BadPrime], ?_, by norm_num [row31132BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row31132Entries_bound : ∀ e ∈ row31132Entries, e.1 < 92945 := by
  decide +kernel

private theorem row31132Entries_support : ∀ e ∈ row31132Entries,
    (∃ j, e.1 = (row31132RawCoord j).val) ∨ (∃ j, e.1 = (row31132Bad j).val) := by
  intro e he
  simp only [row31132Entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inl ⟨11, rfl⟩

private theorem row31132small (c : Fin 92945)
    (hc : lookup row31132Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row31132cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row31132Entries row31132RawCoord row31132Bad row31132BadPrime
    row31132Bad_certified row31132Entries_bound row31132Entries_support c hc
  simpa only [row31132cert_original] using hout

/-- Actual localized matrix relation for source row 31132 at residual slot 38. -/
theorem localizedResidualRow31132 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (31132 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row31132A row31132B row31132hab row31132NormNat row31132absNorm_scaled row31132cert row31132hprime row31132hcoord
    row31132hb row31132hr row31132cover (31132 : Fin 149155) row31132Entries row31132decode row31132parity row31132small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 38. -/
theorem certifiedRow_83456 : certifiedRow (83456 : Fin 92618) = (31132 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 38 = 31132
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83456. -/
theorem localizedResidualRow31132_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83456 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83456]
  exact localizedResidualRow31132 χ

assert_axioms_only localizedResidualRow31132
assert_axioms_only certifiedRow_83456
assert_axioms_only localizedResidualRow31132_at_certifiedIndex

#print sig localizedResidualRow31132
#print sig certifiedRow_83456
#print sig localizedResidualRow31132_at_certifiedIndex
#print axioms localizedResidualRow31132
#print axioms certifiedRow_83456
#print axioms localizedResidualRow31132_at_certifiedIndex

end Source31132

namespace Source94637

/-- Producer values rebuilt from RelationInput.txt line 94638. -/
private def row94637A : ℤ := 5245342655060
private def row94637B : ℤ := 1
private theorem row94637hab : row94637A ≠ 0 ∨ row94637B ≠ 0 :=
  Or.inr (by decide : row94637B ≠ 0)

/-- Exact 23-entry signed-field encoding of actual source row 94637. -/
private def row94637Entries : List Entry :=
  [(0,2), (1,21), (2,2), (6,7), (8,5), (9,3), (10,5), (12,5), (13,3), (22,2), (42,2), (44,2),
    (60,2), (125,2), (303,2), (614,2), (2296,2), (2452,2), (5525,2), (5735,2), (7285,2), (26059,2),
    (41852,2)]

/-- Original raw coordinates of the 14 selected root certificates. -/
def row94637RawCoord : Fin 14 → Fin 92945 :=
  ![22, 42, 44, 60, 125, 303, 614, 2296, 2452, 5525, 5735, 7285, 26059, 41852]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row94637Datum : Fin 14 → Datum :=
  ![Elkies28.K28R000.datum007, Elkies28.K28R000.datum027, Elkies28.K28R000.datum029,
    Elkies28.K28R000.datum045, Elkies28.K28R000.datum110, Elkies28.K28R001.datum088,
    Elkies28.K28R002.datum199, Elkies28.K28R011.datum081, Elkies28.K28R012.datum037,
    Elkies28.K28R027.datum108, Elkies28.K28R028.datum118, Elkies28.K28R036.datum068,
    Elkies28.K28Q021.datum242, Elkies28.K28Q061.datum035]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row94637RationalPrime : Fin 14 → ℕ :=
  ![59, 157, 173, 269, 641, 1901, 4567, 20123, 21961, 55127, 57269, 73897, 300719, 505559]

/-- Exact absolute ideal norm; the algebraic norm below retains sign -1. -/
private def row94637NormNat : ℕ :=
  2^21 * 3^1 * 5^6 * 7^4 * 11^2 * 13^4 * 17^4 *
    19^2 * 59^1 * 157^1 * 173^1 * 269^1 * 641^1 * 1901^1 *
    4567^1 * 20123^1 * 21961^1 * 55127^1 * 57269^1 * 73897^1 * 300719^1 *
    505559^1

private def row94637Integral : 𝓞 K28Cubic.K :=
  (((row94637A * K28Cubic.c1 - row94637B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row94637B : 𝓞 K28Cubic.K) * theta

private theorem row94637Integral_eq_scaled :
    row94637Integral = Elkies28.K28RowSixteen.scaledRaw row94637A row94637B := rfl

private theorem row94637norm_algebraic :
    Algebra.norm ℤ row94637Integral = -(row94637NormNat : ℤ) := by
  rw [row94637Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row94637A, row94637B, row94637NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row94637norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row94637A row94637B) = -(row94637NormNat : ℤ) := by
  rw [← row94637Integral_eq_scaled]
  exact row94637norm_algebraic

private theorem row94637absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row94637A row94637B}).absNorm =
      row94637NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row94637Integral_eq_scaled, row94637norm_algebraic]
  simp

private theorem row94637datum_rawColumn (j : Fin 14) :
    (row94637Datum j).rawColumn = (row94637RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row94637datum_hcol (j : Fin 14) : (row94637Datum j).rawColumn < 92945 := by
  rw [row94637datum_rawColumn]
  exact (row94637RawCoord j).isLt

private def row94637cert (j : Fin 14) : RootCert :=
  certOfDatum (row94637Datum j) (row94637datum_hcol j)

private theorem row94637cert_original (j : Fin 14) :
    (row94637cert j).original = row94637RawCoord j := by
  apply Fin.ext
  exact row94637datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row94637rawData_at (j : Fin 14) :
    rawData.get (Fin.cast rawData_length.symm (row94637RawCoord j)) =
      K28Column.ofDatum (row94637Datum j) := by
  fin_cases j <;> rfl

private theorem row94637rawPrime_eq (j : Fin 14) :
    rawPrime (row94637RawCoord j) = (row94637Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row94637RawCoord j))).prime = _
  rw [row94637rawData_at]
  rfl

private theorem row94637hprime (j : Fin 14) :
    rawPrime (row94637cert j).original = primeOfCert (row94637cert j) := by
  rw [row94637cert_original, row94637rawPrime_eq]
  exact (primeOfCert_certOfDatum (row94637Datum j) (row94637datum_hcol j)).symm

private theorem row94637datum_prime (j : Fin 14) :
    (row94637Datum j).rationalPrime = row94637RationalPrime j := by
  fin_cases j <;> rfl

private theorem row94637cert_p (j : Fin 14) :
    (row94637cert j).p = row94637RationalPrime j := row94637datum_prime j

private theorem row94637hb (j : Fin 14) : ¬((row94637cert j).p : ℤ) ∣ row94637B := by
  rw [row94637cert_p]
  fin_cases j <;> norm_num [row94637B, row94637RationalPrime]

private theorem row94637hr (j : Fin 14) :
    (row94637A : ZMod (row94637cert j).p) + (row94637B : ZMod (row94637cert j).p) * (row94637cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row94637cert, row94637Datum, certOfDatum, row94637A, row94637B] <;> decide +kernel

private theorem row94637datum_norm_dvd (j : Fin 14) : (row94637Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row94637A row94637B)).natAbs := by
  rw [row94637norm_scaled, row94637datum_prime j]
  fin_cases j <;> norm_num [row94637NormNat, row94637RationalPrime]

private theorem row94637datum_hb (j : Fin 14) :
    ¬((row94637Datum j).rationalPrime : ℤ) ∣ row94637B := row94637hb j

private theorem row94637datum_hr (j : Fin 14) :
    (row94637A : ZMod (row94637Datum j).rationalPrime) +
      (row94637B : ZMod (row94637Datum j).rationalPrime) *
        ((row94637Datum j).rawRoot : ZMod (row94637Datum j).rationalPrime) = 0 := row94637hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row94637datum_mem (j : Fin 14) :
    Elkies28.K28RowSixteen.scaledRaw row94637A row94637B ∈
      (row94637Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row94637A row94637B row94637hab
    (row94637Datum j) (row94637datum_hcol j) (row94637datum_hb j) (row94637datum_hr j) (row94637datum_norm_dvd j)

private def row94637Exponent : Fin 14 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row94637raw_at_cert (j : Fin 14) :
    rawPrincipalExponents row94637A row94637B row94637hab (primeOfCert (row94637cert j)) = row94637Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row94637A row94637B row94637hab (row94637cert j)
    (row94637hb j) (row94637hr j) (row94637Exponent j)
  · rw [row94637cert_p, row94637norm_scaled]
    fin_cases j <;> norm_num [row94637NormNat, row94637RationalPrime, row94637Exponent]
  · rw [row94637cert_p, row94637norm_scaled]
    fin_cases j <;> norm_num [row94637NormNat, row94637RationalPrime, row94637Exponent]

private theorem row94637RawCoord_injective : Function.Injective row94637RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row94637RawCoord] at hv <;> rfl

private theorem row94637hcoord : Function.Injective (fun j => (row94637cert j).original) := by
  intro j l h
  apply row94637RawCoord_injective
  rw [← row94637cert_original j, ← row94637cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row94637RationalPrime_injective : Function.Injective row94637RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row94637RationalPrime] at h <;> rfl

private theorem row94637selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row94637cert j)) := by
  intro j l h
  apply row94637RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row94637cert_p] using ha

private theorem row94637cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row94637NormNat) :
    SmallNine p ∨ ∃ j, p = (row94637cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 59 ∨
      p = 157 ∨
      p = 173 ∨
      p = 269 ∨
      p = 641 ∨
      p = 1901 ∨
      p = 4567 ∨
      p = 20123 ∨
      p = 21961 ∨
      p = 55127 ∨
      p = 57269 ∨
      p = 73897 ∨
      p = 300719 ∨
      p = 505559 := by
    simpa only [
      row94637NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 6) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 59) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 157) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 173) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 269) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 641) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1901) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 4567) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 20123) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 21961) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 55127) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 57269) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 73897) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 300719) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 505559) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 59),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 157),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 173),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 269),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 641),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1901),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 4567),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 20123),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 21961),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 55127),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 57269),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 73897),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 300719),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 505559), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row94637cert_p]; norm_num [row94637RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row94637cert_p]; norm_num [row94637RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row94637cert_p]; norm_num [row94637RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row94637cert_p]; norm_num [row94637RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row94637cert_p]; norm_num [row94637RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row94637cert_p]; norm_num [row94637RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row94637cert_p]; norm_num [row94637RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row94637cert_p]; norm_num [row94637RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row94637cert_p]; norm_num [row94637RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row94637cert_p]; norm_num [row94637RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row94637cert_p]; norm_num [row94637RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row94637cert_p]; norm_num [row94637RationalPrime]⟩
  · exact Or.inr ⟨12, by rw [row94637cert_p]; norm_num [row94637RationalPrime]⟩
  · exact Or.inr ⟨13, by rw [row94637cert_p]; norm_num [row94637RationalPrime]⟩

private theorem row94637decode :
    decode 131072 32 (FullData.rowCode 94637) = row94637Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row94637parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row94637cert j))) :
    (rawPrincipalExponents row94637A row94637B row94637hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row94637cert j))
        (fun j => lookup row94637Entries (row94637cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row94637raw_at_cert, finiteExponents_apply_of_injective row94637selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row94637Bad : Fin 9 → Fin 92945 :=
  ![0, 1, 2, 6, 8, 9, 10, 12, 13]
private def row94637BadPrime : Fin 9 → ℕ :=
  ![2, 2, 3, 5, 7, 11, 13, 17, 19]

private theorem row94637Bad_certified (j : Fin 9) :
    (row94637BadPrime j).Prime ∧ below (rawPrime (row94637Bad j)) = row94637BadPrime j ∧
      SmallNine (row94637BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row94637BadPrime], ?_, by norm_num [row94637BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row94637Entries_bound : ∀ e ∈ row94637Entries, e.1 < 92945 := by
  decide +kernel

private theorem row94637Entries_support : ∀ e ∈ row94637Entries,
    (∃ j, e.1 = (row94637RawCoord j).val) ∨ (∃ j, e.1 = (row94637Bad j).val) := by
  intro e he
  simp only [row94637Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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
  · exact Or.inl ⟨13, rfl⟩

private theorem row94637small (c : Fin 92945)
    (hc : lookup row94637Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row94637cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row94637Entries row94637RawCoord row94637Bad row94637BadPrime
    row94637Bad_certified row94637Entries_bound row94637Entries_support c hc
  simpa only [row94637cert_original] using hout

/-- Actual localized matrix relation for source row 94637 at residual slot 39. -/
theorem localizedResidualRow94637 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (94637 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row94637A row94637B row94637hab row94637NormNat row94637absNorm_scaled row94637cert row94637hprime row94637hcoord
    row94637hb row94637hr row94637cover (94637 : Fin 149155) row94637Entries row94637decode row94637parity row94637small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 39. -/
theorem certifiedRow_83457 : certifiedRow (83457 : Fin 92618) = (94637 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 39 = 94637
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83457. -/
theorem localizedResidualRow94637_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83457 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83457]
  exact localizedResidualRow94637 χ

assert_axioms_only localizedResidualRow94637
assert_axioms_only certifiedRow_83457
assert_axioms_only localizedResidualRow94637_at_certifiedIndex

#print sig localizedResidualRow94637
#print sig certifiedRow_83457
#print sig localizedResidualRow94637_at_certifiedIndex
#print axioms localizedResidualRow94637
#print axioms certifiedRow_83457
#print axioms localizedResidualRow94637_at_certifiedIndex

end Source94637

namespace Source111209

/-- Producer values rebuilt from RelationInput.txt line 111210. -/
private def row111209A : ℤ := 8994144040979
private def row111209B : ℤ := 1
private theorem row111209hab : row111209A ≠ 0 ∨ row111209B ≠ 0 :=
  Or.inr (by decide : row111209B ≠ 0)

/-- Exact 21-entry signed-field encoding of actual source row 111209. -/
private def row111209Entries : List Entry :=
  [(1,21), (2,6), (5,2), (6,7), (8,5), (9,3), (10,5), (11,2), (12,5), (13,3), (22,2), (199,2),
    (240,2), (3145,2), (3246,2), (7979,2), (19582,2), (28113,2), (57762,2), (73608,2), (91319,2)]

/-- Original raw coordinates of the 11 selected root certificates. -/
def row111209RawCoord : Fin 11 → Fin 92945 :=
  ![22, 199, 240, 3145, 3246, 7979, 19582, 28113, 57762, 73608, 91319]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row111209Datum : Fin 11 → Datum :=
  ![Elkies28.K28R000.datum007, Elkies28.K28R000.datum184, Elkies28.K28R001.datum025,
    Elkies28.K28R015.datum130, Elkies28.K28R016.datum031, Elkies28.K28R039.datum162,
    Elkies28.K28Q005.datum165, Elkies28.K28Q026.datum296, Elkies28.K28Z010.datum345,
    Elkies28.K28Z026.datum191, Elkies28.K28Z043.datum902]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row111209RationalPrime : Fin 11 → ℕ :=
  ![59, 1051, 1301, 29303, 30269, 80933, 219577, 326087, 718871, 933217, 1179589]

/-- Exact absolute ideal norm; the algebraic norm below retains sign -1. -/
private def row111209NormNat : ℕ :=
  2^20 * 3^3 * 5^7 * 7^4 * 11^2 * 13^4 * 17^5 *
    19^2 * 59^1 * 1051^1 * 1301^1 * 29303^1 * 30269^1 * 80933^1 *
    219577^1 * 326087^1 * 718871^1 * 933217^1 * 1179589^1

private def row111209Integral : 𝓞 K28Cubic.K :=
  (((row111209A * K28Cubic.c1 - row111209B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row111209B : 𝓞 K28Cubic.K) * theta

private theorem row111209Integral_eq_scaled :
    row111209Integral = Elkies28.K28RowSixteen.scaledRaw row111209A row111209B := rfl

private theorem row111209norm_algebraic :
    Algebra.norm ℤ row111209Integral = -(row111209NormNat : ℤ) := by
  rw [row111209Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row111209A, row111209B, row111209NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row111209norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row111209A row111209B) = -(row111209NormNat : ℤ) := by
  rw [← row111209Integral_eq_scaled]
  exact row111209norm_algebraic

private theorem row111209absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row111209A row111209B}).absNorm =
      row111209NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row111209Integral_eq_scaled, row111209norm_algebraic]
  simp

private theorem row111209datum_rawColumn (j : Fin 11) :
    (row111209Datum j).rawColumn = (row111209RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row111209datum_hcol (j : Fin 11) : (row111209Datum j).rawColumn < 92945 := by
  rw [row111209datum_rawColumn]
  exact (row111209RawCoord j).isLt

private def row111209cert (j : Fin 11) : RootCert :=
  certOfDatum (row111209Datum j) (row111209datum_hcol j)

private theorem row111209cert_original (j : Fin 11) :
    (row111209cert j).original = row111209RawCoord j := by
  apply Fin.ext
  exact row111209datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row111209rawData_at (j : Fin 11) :
    rawData.get (Fin.cast rawData_length.symm (row111209RawCoord j)) =
      K28Column.ofDatum (row111209Datum j) := by
  fin_cases j <;> rfl

private theorem row111209rawPrime_eq (j : Fin 11) :
    rawPrime (row111209RawCoord j) = (row111209Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row111209RawCoord j))).prime = _
  rw [row111209rawData_at]
  rfl

private theorem row111209hprime (j : Fin 11) :
    rawPrime (row111209cert j).original = primeOfCert (row111209cert j) := by
  rw [row111209cert_original, row111209rawPrime_eq]
  exact (primeOfCert_certOfDatum (row111209Datum j) (row111209datum_hcol j)).symm

private theorem row111209datum_prime (j : Fin 11) :
    (row111209Datum j).rationalPrime = row111209RationalPrime j := by
  fin_cases j <;> rfl

private theorem row111209cert_p (j : Fin 11) :
    (row111209cert j).p = row111209RationalPrime j := row111209datum_prime j

private theorem row111209hb (j : Fin 11) : ¬((row111209cert j).p : ℤ) ∣ row111209B := by
  rw [row111209cert_p]
  fin_cases j <;> norm_num [row111209B, row111209RationalPrime]

private theorem row111209hr (j : Fin 11) :
    (row111209A : ZMod (row111209cert j).p) + (row111209B : ZMod (row111209cert j).p) * (row111209cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row111209cert, row111209Datum, certOfDatum, row111209A, row111209B] <;> decide +kernel

private theorem row111209datum_norm_dvd (j : Fin 11) : (row111209Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row111209A row111209B)).natAbs := by
  rw [row111209norm_scaled, row111209datum_prime j]
  fin_cases j <;> norm_num [row111209NormNat, row111209RationalPrime]

private theorem row111209datum_hb (j : Fin 11) :
    ¬((row111209Datum j).rationalPrime : ℤ) ∣ row111209B := row111209hb j

private theorem row111209datum_hr (j : Fin 11) :
    (row111209A : ZMod (row111209Datum j).rationalPrime) +
      (row111209B : ZMod (row111209Datum j).rationalPrime) *
        ((row111209Datum j).rawRoot : ZMod (row111209Datum j).rationalPrime) = 0 := row111209hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row111209datum_mem (j : Fin 11) :
    Elkies28.K28RowSixteen.scaledRaw row111209A row111209B ∈
      (row111209Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row111209A row111209B row111209hab
    (row111209Datum j) (row111209datum_hcol j) (row111209datum_hb j) (row111209datum_hr j) (row111209datum_norm_dvd j)

private def row111209Exponent : Fin 11 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row111209raw_at_cert (j : Fin 11) :
    rawPrincipalExponents row111209A row111209B row111209hab (primeOfCert (row111209cert j)) = row111209Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row111209A row111209B row111209hab (row111209cert j)
    (row111209hb j) (row111209hr j) (row111209Exponent j)
  · rw [row111209cert_p, row111209norm_scaled]
    fin_cases j <;> norm_num [row111209NormNat, row111209RationalPrime, row111209Exponent]
  · rw [row111209cert_p, row111209norm_scaled]
    fin_cases j <;> norm_num [row111209NormNat, row111209RationalPrime, row111209Exponent]

private theorem row111209RawCoord_injective : Function.Injective row111209RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row111209RawCoord] at hv <;> rfl

private theorem row111209hcoord : Function.Injective (fun j => (row111209cert j).original) := by
  intro j l h
  apply row111209RawCoord_injective
  rw [← row111209cert_original j, ← row111209cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row111209RationalPrime_injective : Function.Injective row111209RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row111209RationalPrime] at h <;> rfl

private theorem row111209selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row111209cert j)) := by
  intro j l h
  apply row111209RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row111209cert_p] using ha

private theorem row111209cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row111209NormNat) :
    SmallNine p ∨ ∃ j, p = (row111209cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 59 ∨
      p = 1051 ∨
      p = 1301 ∨
      p = 29303 ∨
      p = 30269 ∨
      p = 80933 ∨
      p = 219577 ∨
      p = 326087 ∨
      p = 718871 ∨
      p = 933217 ∨
      p = 1179589 := by
    simpa only [
      row111209NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 20) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 3) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 7) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 5) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 59) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1051) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1301) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 29303) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 30269) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 80933) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 219577) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 326087) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 718871) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 933217) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1179589) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 59),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1051),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1301),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 29303),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 30269),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 80933),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 219577),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 326087),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 718871),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 933217),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1179589), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row111209cert_p]; norm_num [row111209RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row111209cert_p]; norm_num [row111209RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row111209cert_p]; norm_num [row111209RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row111209cert_p]; norm_num [row111209RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row111209cert_p]; norm_num [row111209RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row111209cert_p]; norm_num [row111209RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row111209cert_p]; norm_num [row111209RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row111209cert_p]; norm_num [row111209RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row111209cert_p]; norm_num [row111209RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row111209cert_p]; norm_num [row111209RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row111209cert_p]; norm_num [row111209RationalPrime]⟩

private theorem row111209decode :
    decode 131072 32 (FullData.rowCode 111209) = row111209Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row111209parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row111209cert j))) :
    (rawPrincipalExponents row111209A row111209B row111209hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row111209cert j))
        (fun j => lookup row111209Entries (row111209cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row111209raw_at_cert, finiteExponents_apply_of_injective row111209selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row111209Bad : Fin 10 → Fin 92945 :=
  ![1, 2, 5, 6, 8, 9, 10, 11, 12, 13]
private def row111209BadPrime : Fin 10 → ℕ :=
  ![2, 3, 5, 5, 7, 11, 13, 17, 17, 19]

private theorem row111209Bad_certified (j : Fin 10) :
    (row111209BadPrime j).Prime ∧ below (rawPrime (row111209Bad j)) = row111209BadPrime j ∧
      SmallNine (row111209BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row111209BadPrime], ?_, by norm_num [row111209BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row111209Entries_bound : ∀ e ∈ row111209Entries, e.1 < 92945 := by
  decide +kernel

private theorem row111209Entries_support : ∀ e ∈ row111209Entries,
    (∃ j, e.1 = (row111209RawCoord j).val) ∨ (∃ j, e.1 = (row111209Bad j).val) := by
  intro e he
  simp only [row111209Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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

private theorem row111209small (c : Fin 92945)
    (hc : lookup row111209Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row111209cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row111209Entries row111209RawCoord row111209Bad row111209BadPrime
    row111209Bad_certified row111209Entries_bound row111209Entries_support c hc
  simpa only [row111209cert_original] using hout

/-- Actual localized matrix relation for source row 111209 at residual slot 40. -/
theorem localizedResidualRow111209 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (111209 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row111209A row111209B row111209hab row111209NormNat row111209absNorm_scaled row111209cert row111209hprime row111209hcoord
    row111209hb row111209hr row111209cover (111209 : Fin 149155) row111209Entries row111209decode row111209parity row111209small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 40. -/
theorem certifiedRow_83458 : certifiedRow (83458 : Fin 92618) = (111209 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 40 = 111209
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83458. -/
theorem localizedResidualRow111209_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83458 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83458]
  exact localizedResidualRow111209 χ

assert_axioms_only localizedResidualRow111209
assert_axioms_only certifiedRow_83458
assert_axioms_only localizedResidualRow111209_at_certifiedIndex

#print sig localizedResidualRow111209
#print sig certifiedRow_83458
#print sig localizedResidualRow111209_at_certifiedIndex
#print axioms localizedResidualRow111209
#print axioms certifiedRow_83458
#print axioms localizedResidualRow111209_at_certifiedIndex

end Source111209

end
end Elkies28.K28ResidualRowBatchFive
