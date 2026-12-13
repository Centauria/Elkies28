import K28UniformCSRPrincipalRelations
import KrylovData.Tables.ResidualRow
import K28CertifiedRowKernel
import K28Audit.AxiomCheck

/-!
# Four literal residual-row localized matrix relations (slots 23--26)

Only source rows 38399, 39369, 73163 and 110028 are treated, at certified
positions 83441, 83442, 83443 and 83444 respectively.  The proofs use actual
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

namespace Elkies28.K28ResidualRowBatchTwo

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

namespace Source38399

/-- Producer values rebuilt from RelationInput.txt line 38400. -/
private def row38399A : ℤ := -5465607193810
private def row38399B : ℤ := 3
private theorem row38399hab : row38399A ≠ 0 ∨ row38399B ≠ 0 :=
  Or.inr (by decide : row38399B ≠ 0)

/-- Exact 21-entry signed-field encoding of actual source row 38399. -/
private def row38399Entries : List Entry :=
  [(0,2), (1,21), (6,7), (8,5), (9,3), (10,5), (12,5), (13,3), (21,2), (25,2), (78,2), (194,2),
    (677,2), (9507,2), (9786,2), (10421,2), (10828,2), (10984,2), (11407,2), (15988,2), (25796,2)]

/-- Original raw coordinates of the 13 selected root certificates. -/
def row38399RawCoord : Fin 13 → Fin 92945 :=
  ![21, 25, 78, 194, 677, 9507, 9786, 10421, 10828, 10984, 11407, 15988, 25796]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row38399Datum : Fin 13 → Datum :=
  ![Elkies28.K28R000.datum006, Elkies28.K28R000.datum010, Elkies28.K28R000.datum063,
    Elkies28.K28R000.datum179, Elkies28.K28R003.datum062, Elkies28.K28R047.datum090,
    Elkies28.K28R048.datum169, Elkies28.K28R052.datum004, Elkies28.K28R054.datum011,
    Elkies28.K28R054.datum167, Elkies28.K28R056.datum190, Elkies28.K28R079.datum171,
    Elkies28.K28Q020.datum379]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row38399RationalPrime : Fin 13 → ℕ :=
  ![47, 67, 359, 1019, 5189, 99079, 102407, 110023, 114809, 116461, 120943, 174583, 297151]

/-- Exact absolute ideal norm; the algebraic norm below retains sign 1. -/
private def row38399NormNat : ℕ :=
  2^21 * 5^6 * 7^4 * 11^2 * 13^4 * 17^4 * 19^2 *
    47^1 * 67^1 * 359^1 * 1019^1 * 5189^1 * 99079^1 * 102407^1 *
    110023^1 * 114809^1 * 116461^1 * 120943^1 * 174583^1 * 297151^1

private def row38399Integral : 𝓞 K28Cubic.K :=
  (((row38399A * K28Cubic.c1 - row38399B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row38399B : 𝓞 K28Cubic.K) * theta

private theorem row38399Integral_eq_scaled :
    row38399Integral = Elkies28.K28RowSixteen.scaledRaw row38399A row38399B := rfl

private theorem row38399norm_algebraic :
    Algebra.norm ℤ row38399Integral = (row38399NormNat : ℤ) := by
  rw [row38399Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row38399A, row38399B, row38399NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row38399norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row38399A row38399B) = (row38399NormNat : ℤ) := by
  rw [← row38399Integral_eq_scaled]
  exact row38399norm_algebraic

private theorem row38399absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row38399A row38399B}).absNorm =
      row38399NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row38399Integral_eq_scaled, row38399norm_algebraic]
  simp

private theorem row38399datum_rawColumn (j : Fin 13) :
    (row38399Datum j).rawColumn = (row38399RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row38399datum_hcol (j : Fin 13) : (row38399Datum j).rawColumn < 92945 := by
  rw [row38399datum_rawColumn]
  exact (row38399RawCoord j).isLt

private def row38399cert (j : Fin 13) : RootCert :=
  certOfDatum (row38399Datum j) (row38399datum_hcol j)

private theorem row38399cert_original (j : Fin 13) :
    (row38399cert j).original = row38399RawCoord j := by
  apply Fin.ext
  exact row38399datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row38399rawData_at (j : Fin 13) :
    rawData.get (Fin.cast rawData_length.symm (row38399RawCoord j)) =
      K28Column.ofDatum (row38399Datum j) := by
  fin_cases j <;> rfl

private theorem row38399rawPrime_eq (j : Fin 13) :
    rawPrime (row38399RawCoord j) = (row38399Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row38399RawCoord j))).prime = _
  rw [row38399rawData_at]
  rfl

private theorem row38399hprime (j : Fin 13) :
    rawPrime (row38399cert j).original = primeOfCert (row38399cert j) := by
  rw [row38399cert_original, row38399rawPrime_eq]
  exact (primeOfCert_certOfDatum (row38399Datum j) (row38399datum_hcol j)).symm

private theorem row38399datum_prime (j : Fin 13) :
    (row38399Datum j).rationalPrime = row38399RationalPrime j := by
  fin_cases j <;> rfl

private theorem row38399cert_p (j : Fin 13) :
    (row38399cert j).p = row38399RationalPrime j := row38399datum_prime j

private theorem row38399hb (j : Fin 13) : ¬((row38399cert j).p : ℤ) ∣ row38399B := by
  rw [row38399cert_p]
  fin_cases j <;> norm_num [row38399B, row38399RationalPrime]

private theorem row38399hr (j : Fin 13) :
    (row38399A : ZMod (row38399cert j).p) + (row38399B : ZMod (row38399cert j).p) * (row38399cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row38399cert, row38399Datum, certOfDatum, row38399A, row38399B] <;> decide +kernel

private theorem row38399datum_norm_dvd (j : Fin 13) : (row38399Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row38399A row38399B)).natAbs := by
  rw [row38399norm_scaled, row38399datum_prime j]
  fin_cases j <;> norm_num [row38399NormNat, row38399RationalPrime]

private theorem row38399datum_hb (j : Fin 13) :
    ¬((row38399Datum j).rationalPrime : ℤ) ∣ row38399B := row38399hb j

private theorem row38399datum_hr (j : Fin 13) :
    (row38399A : ZMod (row38399Datum j).rationalPrime) +
      (row38399B : ZMod (row38399Datum j).rationalPrime) *
        ((row38399Datum j).rawRoot : ZMod (row38399Datum j).rationalPrime) = 0 := row38399hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row38399datum_mem (j : Fin 13) :
    Elkies28.K28RowSixteen.scaledRaw row38399A row38399B ∈
      (row38399Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row38399A row38399B row38399hab
    (row38399Datum j) (row38399datum_hcol j) (row38399datum_hb j) (row38399datum_hr j) (row38399datum_norm_dvd j)

private def row38399Exponent : Fin 13 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row38399raw_at_cert (j : Fin 13) :
    rawPrincipalExponents row38399A row38399B row38399hab (primeOfCert (row38399cert j)) = row38399Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row38399A row38399B row38399hab (row38399cert j)
    (row38399hb j) (row38399hr j) (row38399Exponent j)
  · rw [row38399cert_p, row38399norm_scaled]
    fin_cases j <;> norm_num [row38399NormNat, row38399RationalPrime, row38399Exponent]
  · rw [row38399cert_p, row38399norm_scaled]
    fin_cases j <;> norm_num [row38399NormNat, row38399RationalPrime, row38399Exponent]

private theorem row38399RawCoord_injective : Function.Injective row38399RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row38399RawCoord] at hv <;> rfl

private theorem row38399hcoord : Function.Injective (fun j => (row38399cert j).original) := by
  intro j l h
  apply row38399RawCoord_injective
  rw [← row38399cert_original j, ← row38399cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row38399RationalPrime_injective : Function.Injective row38399RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row38399RationalPrime] at h <;> rfl

private theorem row38399selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row38399cert j)) := by
  intro j l h
  apply row38399RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row38399cert_p] using ha

private theorem row38399cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row38399NormNat) :
    SmallNine p ∨ ∃ j, p = (row38399cert j).p := by
  have hfactor : p = 2 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 47 ∨
      p = 67 ∨
      p = 359 ∨
      p = 1019 ∨
      p = 5189 ∨
      p = 99079 ∨
      p = 102407 ∨
      p = 110023 ∨
      p = 114809 ∨
      p = 116461 ∨
      p = 120943 ∨
      p = 174583 ∨
      p = 297151 := by
    simpa only [
      row38399NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 6) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 47) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 67) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 359) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1019) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5189) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 99079) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 102407) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 110023) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 114809) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 116461) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 120943) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 174583) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 297151) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 47),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 67),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 359),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1019),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5189),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 99079),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 102407),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 110023),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 114809),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 116461),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 120943),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 174583),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 297151), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row38399cert_p]; norm_num [row38399RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row38399cert_p]; norm_num [row38399RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row38399cert_p]; norm_num [row38399RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row38399cert_p]; norm_num [row38399RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row38399cert_p]; norm_num [row38399RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row38399cert_p]; norm_num [row38399RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row38399cert_p]; norm_num [row38399RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row38399cert_p]; norm_num [row38399RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row38399cert_p]; norm_num [row38399RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row38399cert_p]; norm_num [row38399RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row38399cert_p]; norm_num [row38399RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row38399cert_p]; norm_num [row38399RationalPrime]⟩
  · exact Or.inr ⟨12, by rw [row38399cert_p]; norm_num [row38399RationalPrime]⟩

private theorem row38399decode :
    decode 131072 32 (FullData.rowCode 38399) = row38399Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row38399parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row38399cert j))) :
    (rawPrincipalExponents row38399A row38399B row38399hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row38399cert j))
        (fun j => lookup row38399Entries (row38399cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row38399raw_at_cert, finiteExponents_apply_of_injective row38399selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row38399Bad : Fin 8 → Fin 92945 :=
  ![0, 1, 6, 8, 9, 10, 12, 13]
private def row38399BadPrime : Fin 8 → ℕ :=
  ![2, 2, 5, 7, 11, 13, 17, 19]

private theorem row38399Bad_certified (j : Fin 8) :
    (row38399BadPrime j).Prime ∧ below (rawPrime (row38399Bad j)) = row38399BadPrime j ∧
      SmallNine (row38399BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row38399BadPrime], ?_, by norm_num [row38399BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row38399Entries_bound : ∀ e ∈ row38399Entries, e.1 < 92945 := by
  decide +kernel

private theorem row38399Entries_support : ∀ e ∈ row38399Entries,
    (∃ j, e.1 = (row38399RawCoord j).val) ∨ (∃ j, e.1 = (row38399Bad j).val) := by
  intro e he
  simp only [row38399Entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inl ⟨12, rfl⟩

private theorem row38399small (c : Fin 92945)
    (hc : lookup row38399Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row38399cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row38399Entries row38399RawCoord row38399Bad row38399BadPrime
    row38399Bad_certified row38399Entries_bound row38399Entries_support c hc
  simpa only [row38399cert_original] using hout

/-- Actual localized matrix relation for source row 38399 at residual slot 23. -/
theorem localizedResidualRow38399 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (38399 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row38399A row38399B row38399hab row38399NormNat row38399absNorm_scaled row38399cert row38399hprime row38399hcoord
    row38399hb row38399hr row38399cover (38399 : Fin 149155) row38399Entries row38399decode row38399parity row38399small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 23. -/
theorem certifiedRow_83441 : certifiedRow (83441 : Fin 92618) = (38399 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 23 = 38399
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83441. -/
theorem localizedResidualRow38399_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83441 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83441]
  exact localizedResidualRow38399 χ

assert_axioms_only localizedResidualRow38399
assert_axioms_only certifiedRow_83441
assert_axioms_only localizedResidualRow38399_at_certifiedIndex

#print sig localizedResidualRow38399
#print sig certifiedRow_83441
#print sig localizedResidualRow38399_at_certifiedIndex
#print axioms localizedResidualRow38399
#print axioms certifiedRow_83441
#print axioms localizedResidualRow38399_at_certifiedIndex

end Source38399

namespace Source39369

/-- Producer values rebuilt from RelationInput.txt line 39370. -/
private def row39369A : ℤ := -5270169173569
private def row39369B : ℤ := 2
private theorem row39369hab : row39369A ≠ 0 ∨ row39369B ≠ 0 :=
  Or.inr (by decide : row39369B ≠ 0)

/-- Exact 20-entry signed-field encoding of actual source row 39369. -/
private def row39369Entries : List Entry :=
  [(1,19), (3,6), (6,7), (8,5), (9,3), (10,5), (12,5), (13,3), (27,2), (95,2), (112,2), (158,2),
    (626,2), (6760,2), (7407,2), (15898,2), (16926,2), (17107,2), (45659,2), (53220,2)]

/-- Original raw coordinates of the 12 selected root certificates. -/
def row39369RawCoord : Fin 12 → Fin 92945 :=
  ![27, 95, 112, 158, 626, 6760, 7407, 15898, 16926, 17107, 45659, 53220]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row39369Datum : Fin 12 → Datum :=
  ![Elkies28.K28R000.datum012, Elkies28.K28R000.datum080, Elkies28.K28R000.datum097,
    Elkies28.K28R000.datum143, Elkies28.K28R003.datum011, Elkies28.K28R033.datum143,
    Elkies28.K28R036.datum190, Elkies28.K28R079.datum081, Elkies28.K28R084.datum109,
    Elkies28.K28R085.datum090, Elkies28.K28Q070.datum242, Elkies28.K28Z005.datum803]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row39369RationalPrime : Fin 12 → ℕ :=
  ![83, 461, 569, 821, 4679, 68351, 75161, 173491, 186187, 188437, 556069, 657493]

/-- Exact absolute ideal norm; the algebraic norm below retains sign 1. -/
private def row39369NormNat : ℕ :=
  2^21 * 3^3 * 5^6 * 7^4 * 11^2 * 13^4 * 17^4 *
    19^2 * 83^1 * 461^1 * 569^1 * 821^1 * 4679^1 * 68351^1 *
    75161^1 * 173491^1 * 186187^1 * 188437^1 * 556069^1 * 657493^1

private def row39369Integral : 𝓞 K28Cubic.K :=
  (((row39369A * K28Cubic.c1 - row39369B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row39369B : 𝓞 K28Cubic.K) * theta

private theorem row39369Integral_eq_scaled :
    row39369Integral = Elkies28.K28RowSixteen.scaledRaw row39369A row39369B := rfl

private theorem row39369norm_algebraic :
    Algebra.norm ℤ row39369Integral = (row39369NormNat : ℤ) := by
  rw [row39369Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row39369A, row39369B, row39369NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row39369norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row39369A row39369B) = (row39369NormNat : ℤ) := by
  rw [← row39369Integral_eq_scaled]
  exact row39369norm_algebraic

private theorem row39369absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row39369A row39369B}).absNorm =
      row39369NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row39369Integral_eq_scaled, row39369norm_algebraic]
  simp

private theorem row39369datum_rawColumn (j : Fin 12) :
    (row39369Datum j).rawColumn = (row39369RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row39369datum_hcol (j : Fin 12) : (row39369Datum j).rawColumn < 92945 := by
  rw [row39369datum_rawColumn]
  exact (row39369RawCoord j).isLt

private def row39369cert (j : Fin 12) : RootCert :=
  certOfDatum (row39369Datum j) (row39369datum_hcol j)

private theorem row39369cert_original (j : Fin 12) :
    (row39369cert j).original = row39369RawCoord j := by
  apply Fin.ext
  exact row39369datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row39369rawData_at (j : Fin 12) :
    rawData.get (Fin.cast rawData_length.symm (row39369RawCoord j)) =
      K28Column.ofDatum (row39369Datum j) := by
  fin_cases j <;> rfl

private theorem row39369rawPrime_eq (j : Fin 12) :
    rawPrime (row39369RawCoord j) = (row39369Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row39369RawCoord j))).prime = _
  rw [row39369rawData_at]
  rfl

private theorem row39369hprime (j : Fin 12) :
    rawPrime (row39369cert j).original = primeOfCert (row39369cert j) := by
  rw [row39369cert_original, row39369rawPrime_eq]
  exact (primeOfCert_certOfDatum (row39369Datum j) (row39369datum_hcol j)).symm

private theorem row39369datum_prime (j : Fin 12) :
    (row39369Datum j).rationalPrime = row39369RationalPrime j := by
  fin_cases j <;> rfl

private theorem row39369cert_p (j : Fin 12) :
    (row39369cert j).p = row39369RationalPrime j := row39369datum_prime j

private theorem row39369hb (j : Fin 12) : ¬((row39369cert j).p : ℤ) ∣ row39369B := by
  rw [row39369cert_p]
  fin_cases j <;> norm_num [row39369B, row39369RationalPrime]

private theorem row39369hr (j : Fin 12) :
    (row39369A : ZMod (row39369cert j).p) + (row39369B : ZMod (row39369cert j).p) * (row39369cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row39369cert, row39369Datum, certOfDatum, row39369A, row39369B] <;> decide +kernel

private theorem row39369datum_norm_dvd (j : Fin 12) : (row39369Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row39369A row39369B)).natAbs := by
  rw [row39369norm_scaled, row39369datum_prime j]
  fin_cases j <;> norm_num [row39369NormNat, row39369RationalPrime]

private theorem row39369datum_hb (j : Fin 12) :
    ¬((row39369Datum j).rationalPrime : ℤ) ∣ row39369B := row39369hb j

private theorem row39369datum_hr (j : Fin 12) :
    (row39369A : ZMod (row39369Datum j).rationalPrime) +
      (row39369B : ZMod (row39369Datum j).rationalPrime) *
        ((row39369Datum j).rawRoot : ZMod (row39369Datum j).rationalPrime) = 0 := row39369hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row39369datum_mem (j : Fin 12) :
    Elkies28.K28RowSixteen.scaledRaw row39369A row39369B ∈
      (row39369Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row39369A row39369B row39369hab
    (row39369Datum j) (row39369datum_hcol j) (row39369datum_hb j) (row39369datum_hr j) (row39369datum_norm_dvd j)

private def row39369Exponent : Fin 12 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row39369raw_at_cert (j : Fin 12) :
    rawPrincipalExponents row39369A row39369B row39369hab (primeOfCert (row39369cert j)) = row39369Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row39369A row39369B row39369hab (row39369cert j)
    (row39369hb j) (row39369hr j) (row39369Exponent j)
  · rw [row39369cert_p, row39369norm_scaled]
    fin_cases j <;> norm_num [row39369NormNat, row39369RationalPrime, row39369Exponent]
  · rw [row39369cert_p, row39369norm_scaled]
    fin_cases j <;> norm_num [row39369NormNat, row39369RationalPrime, row39369Exponent]

private theorem row39369RawCoord_injective : Function.Injective row39369RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row39369RawCoord] at hv <;> rfl

private theorem row39369hcoord : Function.Injective (fun j => (row39369cert j).original) := by
  intro j l h
  apply row39369RawCoord_injective
  rw [← row39369cert_original j, ← row39369cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row39369RationalPrime_injective : Function.Injective row39369RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row39369RationalPrime] at h <;> rfl

private theorem row39369selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row39369cert j)) := by
  intro j l h
  apply row39369RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row39369cert_p] using ha

private theorem row39369cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row39369NormNat) :
    SmallNine p ∨ ∃ j, p = (row39369cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 83 ∨
      p = 461 ∨
      p = 569 ∨
      p = 821 ∨
      p = 4679 ∨
      p = 68351 ∨
      p = 75161 ∨
      p = 173491 ∨
      p = 186187 ∨
      p = 188437 ∨
      p = 556069 ∨
      p = 657493 := by
    simpa only [
      row39369NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 3) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 6) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 83) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 461) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 569) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 821) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 4679) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 68351) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 75161) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 173491) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 186187) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 188437) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 556069) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 657493) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 83),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 461),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 569),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 821),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 4679),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 68351),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 75161),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 173491),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 186187),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 188437),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 556069),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 657493), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row39369cert_p]; norm_num [row39369RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row39369cert_p]; norm_num [row39369RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row39369cert_p]; norm_num [row39369RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row39369cert_p]; norm_num [row39369RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row39369cert_p]; norm_num [row39369RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row39369cert_p]; norm_num [row39369RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row39369cert_p]; norm_num [row39369RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row39369cert_p]; norm_num [row39369RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row39369cert_p]; norm_num [row39369RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row39369cert_p]; norm_num [row39369RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row39369cert_p]; norm_num [row39369RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row39369cert_p]; norm_num [row39369RationalPrime]⟩

private theorem row39369decode :
    decode 131072 32 (FullData.rowCode 39369) = row39369Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row39369parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row39369cert j))) :
    (rawPrincipalExponents row39369A row39369B row39369hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row39369cert j))
        (fun j => lookup row39369Entries (row39369cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row39369raw_at_cert, finiteExponents_apply_of_injective row39369selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row39369Bad : Fin 8 → Fin 92945 :=
  ![1, 3, 6, 8, 9, 10, 12, 13]
private def row39369BadPrime : Fin 8 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19]

private theorem row39369Bad_certified (j : Fin 8) :
    (row39369BadPrime j).Prime ∧ below (rawPrime (row39369Bad j)) = row39369BadPrime j ∧
      SmallNine (row39369BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row39369BadPrime], ?_, by norm_num [row39369BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row39369Entries_bound : ∀ e ∈ row39369Entries, e.1 < 92945 := by
  decide +kernel

private theorem row39369Entries_support : ∀ e ∈ row39369Entries,
    (∃ j, e.1 = (row39369RawCoord j).val) ∨ (∃ j, e.1 = (row39369Bad j).val) := by
  intro e he
  simp only [row39369Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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

private theorem row39369small (c : Fin 92945)
    (hc : lookup row39369Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row39369cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row39369Entries row39369RawCoord row39369Bad row39369BadPrime
    row39369Bad_certified row39369Entries_bound row39369Entries_support c hc
  simpa only [row39369cert_original] using hout

/-- Actual localized matrix relation for source row 39369 at residual slot 24. -/
theorem localizedResidualRow39369 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (39369 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row39369A row39369B row39369hab row39369NormNat row39369absNorm_scaled row39369cert row39369hprime row39369hcoord
    row39369hb row39369hr row39369cover (39369 : Fin 149155) row39369Entries row39369decode row39369parity row39369small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 24. -/
theorem certifiedRow_83442 : certifiedRow (83442 : Fin 92618) = (39369 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 24 = 39369
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83442. -/
theorem localizedResidualRow39369_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83442 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83442]
  exact localizedResidualRow39369 χ

assert_axioms_only localizedResidualRow39369
assert_axioms_only certifiedRow_83442
assert_axioms_only localizedResidualRow39369_at_certifiedIndex

#print sig localizedResidualRow39369
#print sig certifiedRow_83442
#print sig localizedResidualRow39369_at_certifiedIndex
#print axioms localizedResidualRow39369
#print axioms certifiedRow_83442
#print axioms localizedResidualRow39369_at_certifiedIndex

end Source39369

namespace Source73163

/-- Producer values rebuilt from RelationInput.txt line 73164. -/
private def row73163A : ℤ := 1355323288088
private def row73163B : ℤ := 1
private theorem row73163hab : row73163A ≠ 0 ∨ row73163B ≠ 0 :=
  Or.inr (by decide : row73163B ≠ 0)

/-- Exact 20-entry signed-field encoding of actual source row 73163. -/
private def row73163Entries : List Entry :=
  [(0,2), (1,21), (2,2), (6,7), (8,5), (9,3), (10,5), (12,5), (13,3), (161,2), (165,2), (1169,2),
    (2658,2), (7266,2), (10010,2), (18168,2), (20539,2), (26753,2), (31902,2), (86181,2)]

/-- Original raw coordinates of the 11 selected root certificates. -/
def row73163RawCoord : Fin 11 → Fin 92945 :=
  ![161, 165, 1169, 2658, 7266, 10010, 18168, 20539, 26753, 31902, 86181]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row73163Datum : Fin 11 → Datum :=
  ![Elkies28.K28R000.datum146, Elkies28.K28R000.datum150, Elkies28.K28R005.datum154,
    Elkies28.K28R013.datum043, Elkies28.K28R036.datum049, Elkies28.K28R049.datum193,
    Elkies28.K28Q001.datum351, Elkies28.K28Q007.datum322, Elkies28.K28Q023.datum136,
    Elkies28.K28Q036.datum085, Elkies28.K28Z038.datum764]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row73163RationalPrime : Fin 11 → ℕ :=
  ![827, 863, 9467, 23869, 73681, 105143, 201923, 231367, 309437, 375407, 1106977]

/-- Exact absolute ideal norm; the algebraic norm below retains sign 1. -/
private def row73163NormNat : ℕ :=
  2^21 * 3^1 * 5^6 * 7^4 * 11^2 * 13^4 * 17^4 *
    19^2 * 827^1 * 863^1 * 9467^1 * 23869^1 * 73681^1 * 105143^1 *
    201923^1 * 231367^1 * 309437^1 * 375407^1 * 1106977^1

private def row73163Integral : 𝓞 K28Cubic.K :=
  (((row73163A * K28Cubic.c1 - row73163B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row73163B : 𝓞 K28Cubic.K) * theta

private theorem row73163Integral_eq_scaled :
    row73163Integral = Elkies28.K28RowSixteen.scaledRaw row73163A row73163B := rfl

private theorem row73163norm_algebraic :
    Algebra.norm ℤ row73163Integral = (row73163NormNat : ℤ) := by
  rw [row73163Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row73163A, row73163B, row73163NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row73163norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row73163A row73163B) = (row73163NormNat : ℤ) := by
  rw [← row73163Integral_eq_scaled]
  exact row73163norm_algebraic

private theorem row73163absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row73163A row73163B}).absNorm =
      row73163NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row73163Integral_eq_scaled, row73163norm_algebraic]
  simp

private theorem row73163datum_rawColumn (j : Fin 11) :
    (row73163Datum j).rawColumn = (row73163RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row73163datum_hcol (j : Fin 11) : (row73163Datum j).rawColumn < 92945 := by
  rw [row73163datum_rawColumn]
  exact (row73163RawCoord j).isLt

private def row73163cert (j : Fin 11) : RootCert :=
  certOfDatum (row73163Datum j) (row73163datum_hcol j)

private theorem row73163cert_original (j : Fin 11) :
    (row73163cert j).original = row73163RawCoord j := by
  apply Fin.ext
  exact row73163datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row73163rawData_at (j : Fin 11) :
    rawData.get (Fin.cast rawData_length.symm (row73163RawCoord j)) =
      K28Column.ofDatum (row73163Datum j) := by
  fin_cases j <;> rfl

private theorem row73163rawPrime_eq (j : Fin 11) :
    rawPrime (row73163RawCoord j) = (row73163Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row73163RawCoord j))).prime = _
  rw [row73163rawData_at]
  rfl

private theorem row73163hprime (j : Fin 11) :
    rawPrime (row73163cert j).original = primeOfCert (row73163cert j) := by
  rw [row73163cert_original, row73163rawPrime_eq]
  exact (primeOfCert_certOfDatum (row73163Datum j) (row73163datum_hcol j)).symm

private theorem row73163datum_prime (j : Fin 11) :
    (row73163Datum j).rationalPrime = row73163RationalPrime j := by
  fin_cases j <;> rfl

private theorem row73163cert_p (j : Fin 11) :
    (row73163cert j).p = row73163RationalPrime j := row73163datum_prime j

private theorem row73163hb (j : Fin 11) : ¬((row73163cert j).p : ℤ) ∣ row73163B := by
  rw [row73163cert_p]
  fin_cases j <;> norm_num [row73163B, row73163RationalPrime]

private theorem row73163hr (j : Fin 11) :
    (row73163A : ZMod (row73163cert j).p) + (row73163B : ZMod (row73163cert j).p) * (row73163cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row73163cert, row73163Datum, certOfDatum, row73163A, row73163B] <;> decide +kernel

private theorem row73163datum_norm_dvd (j : Fin 11) : (row73163Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row73163A row73163B)).natAbs := by
  rw [row73163norm_scaled, row73163datum_prime j]
  fin_cases j <;> norm_num [row73163NormNat, row73163RationalPrime]

private theorem row73163datum_hb (j : Fin 11) :
    ¬((row73163Datum j).rationalPrime : ℤ) ∣ row73163B := row73163hb j

private theorem row73163datum_hr (j : Fin 11) :
    (row73163A : ZMod (row73163Datum j).rationalPrime) +
      (row73163B : ZMod (row73163Datum j).rationalPrime) *
        ((row73163Datum j).rawRoot : ZMod (row73163Datum j).rationalPrime) = 0 := row73163hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row73163datum_mem (j : Fin 11) :
    Elkies28.K28RowSixteen.scaledRaw row73163A row73163B ∈
      (row73163Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row73163A row73163B row73163hab
    (row73163Datum j) (row73163datum_hcol j) (row73163datum_hb j) (row73163datum_hr j) (row73163datum_norm_dvd j)

private def row73163Exponent : Fin 11 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row73163raw_at_cert (j : Fin 11) :
    rawPrincipalExponents row73163A row73163B row73163hab (primeOfCert (row73163cert j)) = row73163Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row73163A row73163B row73163hab (row73163cert j)
    (row73163hb j) (row73163hr j) (row73163Exponent j)
  · rw [row73163cert_p, row73163norm_scaled]
    fin_cases j <;> norm_num [row73163NormNat, row73163RationalPrime, row73163Exponent]
  · rw [row73163cert_p, row73163norm_scaled]
    fin_cases j <;> norm_num [row73163NormNat, row73163RationalPrime, row73163Exponent]

private theorem row73163RawCoord_injective : Function.Injective row73163RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row73163RawCoord] at hv <;> rfl

private theorem row73163hcoord : Function.Injective (fun j => (row73163cert j).original) := by
  intro j l h
  apply row73163RawCoord_injective
  rw [← row73163cert_original j, ← row73163cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row73163RationalPrime_injective : Function.Injective row73163RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row73163RationalPrime] at h <;> rfl

private theorem row73163selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row73163cert j)) := by
  intro j l h
  apply row73163RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row73163cert_p] using ha

private theorem row73163cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row73163NormNat) :
    SmallNine p ∨ ∃ j, p = (row73163cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 827 ∨
      p = 863 ∨
      p = 9467 ∨
      p = 23869 ∨
      p = 73681 ∨
      p = 105143 ∨
      p = 201923 ∨
      p = 231367 ∨
      p = 309437 ∨
      p = 375407 ∨
      p = 1106977 := by
    simpa only [
      row73163NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 6) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 827) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 863) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 9467) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 23869) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 73681) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 105143) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 201923) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 231367) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 309437) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 375407) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1106977) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 827),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 863),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 9467),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 23869),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 73681),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 105143),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 201923),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 231367),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 309437),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 375407),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1106977), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row73163cert_p]; norm_num [row73163RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row73163cert_p]; norm_num [row73163RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row73163cert_p]; norm_num [row73163RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row73163cert_p]; norm_num [row73163RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row73163cert_p]; norm_num [row73163RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row73163cert_p]; norm_num [row73163RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row73163cert_p]; norm_num [row73163RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row73163cert_p]; norm_num [row73163RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row73163cert_p]; norm_num [row73163RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row73163cert_p]; norm_num [row73163RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row73163cert_p]; norm_num [row73163RationalPrime]⟩

private theorem row73163decode :
    decode 131072 32 (FullData.rowCode 73163) = row73163Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row73163parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row73163cert j))) :
    (rawPrincipalExponents row73163A row73163B row73163hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row73163cert j))
        (fun j => lookup row73163Entries (row73163cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row73163raw_at_cert, finiteExponents_apply_of_injective row73163selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row73163Bad : Fin 9 → Fin 92945 :=
  ![0, 1, 2, 6, 8, 9, 10, 12, 13]
private def row73163BadPrime : Fin 9 → ℕ :=
  ![2, 2, 3, 5, 7, 11, 13, 17, 19]

private theorem row73163Bad_certified (j : Fin 9) :
    (row73163BadPrime j).Prime ∧ below (rawPrime (row73163Bad j)) = row73163BadPrime j ∧
      SmallNine (row73163BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row73163BadPrime], ?_, by norm_num [row73163BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row73163Entries_bound : ∀ e ∈ row73163Entries, e.1 < 92945 := by
  decide +kernel

private theorem row73163Entries_support : ∀ e ∈ row73163Entries,
    (∃ j, e.1 = (row73163RawCoord j).val) ∨ (∃ j, e.1 = (row73163Bad j).val) := by
  intro e he
  simp only [row73163Entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem row73163small (c : Fin 92945)
    (hc : lookup row73163Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row73163cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row73163Entries row73163RawCoord row73163Bad row73163BadPrime
    row73163Bad_certified row73163Entries_bound row73163Entries_support c hc
  simpa only [row73163cert_original] using hout

/-- Actual localized matrix relation for source row 73163 at residual slot 25. -/
theorem localizedResidualRow73163 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (73163 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row73163A row73163B row73163hab row73163NormNat row73163absNorm_scaled row73163cert row73163hprime row73163hcoord
    row73163hb row73163hr row73163cover (73163 : Fin 149155) row73163Entries row73163decode row73163parity row73163small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 25. -/
theorem certifiedRow_83443 : certifiedRow (83443 : Fin 92618) = (73163 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 25 = 73163
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83443. -/
theorem localizedResidualRow73163_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83443 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83443]
  exact localizedResidualRow73163 χ

assert_axioms_only localizedResidualRow73163
assert_axioms_only certifiedRow_83443
assert_axioms_only localizedResidualRow73163_at_certifiedIndex

#print sig localizedResidualRow73163
#print sig certifiedRow_83443
#print sig localizedResidualRow73163_at_certifiedIndex
#print axioms localizedResidualRow73163
#print axioms certifiedRow_83443
#print axioms localizedResidualRow73163_at_certifiedIndex

end Source73163

namespace Source110028

/-- Producer values rebuilt from RelationInput.txt line 110029. -/
private def row110028A : ℤ := 8695625795832
private def row110028B : ℤ := 5
private theorem row110028hab : row110028A ≠ 0 ∨ row110028B ≠ 0 :=
  Or.inr (by decide : row110028B ≠ 0)

/-- Exact 22-entry signed-field encoding of actual source row 110028. -/
private def row110028Entries : List Entry :=
  [(0,2), (1,21), (4,2), (6,5), (8,5), (9,3), (10,5), (12,5), (13,3), (18,2), (29,2), (71,2),
    (220,2), (298,2), (1080,2), (1941,2), (5916,2), (10534,2), (19281,2), (29529,2), (47342,2),
    (82110,2)]

/-- Original raw coordinates of the 13 selected root certificates. -/
def row110028RawCoord : Fin 13 → Fin 92945 :=
  ![18, 29, 71, 220, 298, 1080, 1941, 5916, 10534, 19281, 29529, 47342, 82110]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row110028Datum : Fin 13 → Datum :=
  ![Elkies28.K28R000.datum003, Elkies28.K28R000.datum014, Elkies28.K28R000.datum056,
    Elkies28.K28R001.datum005, Elkies28.K28R001.datum083, Elkies28.K28R005.datum065,
    Elkies28.K28R009.datum126, Elkies28.K28R029.datum099, Elkies28.K28R052.datum117,
    Elkies28.K28Q004.datum264, Elkies28.K28Q030.datum112, Elkies28.K28Q074.datum325,
    Elkies28.K28Z034.datum693]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row110028RationalPrime : Fin 13 → ℕ :=
  ![41, 101, 337, 1181, 1847, 8629, 16811, 59107, 111373, 215863, 344567, 577327, 1051051]

/-- Exact absolute ideal norm; the algebraic norm below retains sign 1. -/
private def row110028NormNat : ℕ :=
  2^21 * 3^1 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 *
    19^2 * 41^1 * 101^1 * 337^1 * 1181^1 * 1847^1 * 8629^1 *
    16811^1 * 59107^1 * 111373^1 * 215863^1 * 344567^1 * 577327^1 * 1051051^1

private def row110028Integral : 𝓞 K28Cubic.K :=
  (((row110028A * K28Cubic.c1 - row110028B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row110028B : 𝓞 K28Cubic.K) * theta

private theorem row110028Integral_eq_scaled :
    row110028Integral = Elkies28.K28RowSixteen.scaledRaw row110028A row110028B := rfl

private theorem row110028norm_algebraic :
    Algebra.norm ℤ row110028Integral = (row110028NormNat : ℤ) := by
  rw [row110028Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row110028A, row110028B, row110028NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row110028norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row110028A row110028B) = (row110028NormNat : ℤ) := by
  rw [← row110028Integral_eq_scaled]
  exact row110028norm_algebraic

private theorem row110028absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row110028A row110028B}).absNorm =
      row110028NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row110028Integral_eq_scaled, row110028norm_algebraic]
  simp

private theorem row110028datum_rawColumn (j : Fin 13) :
    (row110028Datum j).rawColumn = (row110028RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row110028datum_hcol (j : Fin 13) : (row110028Datum j).rawColumn < 92945 := by
  rw [row110028datum_rawColumn]
  exact (row110028RawCoord j).isLt

private def row110028cert (j : Fin 13) : RootCert :=
  certOfDatum (row110028Datum j) (row110028datum_hcol j)

private theorem row110028cert_original (j : Fin 13) :
    (row110028cert j).original = row110028RawCoord j := by
  apply Fin.ext
  exact row110028datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row110028rawData_at (j : Fin 13) :
    rawData.get (Fin.cast rawData_length.symm (row110028RawCoord j)) =
      K28Column.ofDatum (row110028Datum j) := by
  fin_cases j <;> rfl

private theorem row110028rawPrime_eq (j : Fin 13) :
    rawPrime (row110028RawCoord j) = (row110028Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row110028RawCoord j))).prime = _
  rw [row110028rawData_at]
  rfl

private theorem row110028hprime (j : Fin 13) :
    rawPrime (row110028cert j).original = primeOfCert (row110028cert j) := by
  rw [row110028cert_original, row110028rawPrime_eq]
  exact (primeOfCert_certOfDatum (row110028Datum j) (row110028datum_hcol j)).symm

private theorem row110028datum_prime (j : Fin 13) :
    (row110028Datum j).rationalPrime = row110028RationalPrime j := by
  fin_cases j <;> rfl

private theorem row110028cert_p (j : Fin 13) :
    (row110028cert j).p = row110028RationalPrime j := row110028datum_prime j

private theorem row110028hb (j : Fin 13) : ¬((row110028cert j).p : ℤ) ∣ row110028B := by
  rw [row110028cert_p]
  fin_cases j <;> norm_num [row110028B, row110028RationalPrime]

private theorem row110028hr (j : Fin 13) :
    (row110028A : ZMod (row110028cert j).p) + (row110028B : ZMod (row110028cert j).p) * (row110028cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row110028cert, row110028Datum, certOfDatum, row110028A, row110028B] <;> decide +kernel

private theorem row110028datum_norm_dvd (j : Fin 13) : (row110028Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row110028A row110028B)).natAbs := by
  rw [row110028norm_scaled, row110028datum_prime j]
  fin_cases j <;> norm_num [row110028NormNat, row110028RationalPrime]

private theorem row110028datum_hb (j : Fin 13) :
    ¬((row110028Datum j).rationalPrime : ℤ) ∣ row110028B := row110028hb j

private theorem row110028datum_hr (j : Fin 13) :
    (row110028A : ZMod (row110028Datum j).rationalPrime) +
      (row110028B : ZMod (row110028Datum j).rationalPrime) *
        ((row110028Datum j).rawRoot : ZMod (row110028Datum j).rationalPrime) = 0 := row110028hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row110028datum_mem (j : Fin 13) :
    Elkies28.K28RowSixteen.scaledRaw row110028A row110028B ∈
      (row110028Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row110028A row110028B row110028hab
    (row110028Datum j) (row110028datum_hcol j) (row110028datum_hb j) (row110028datum_hr j) (row110028datum_norm_dvd j)

private def row110028Exponent : Fin 13 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row110028raw_at_cert (j : Fin 13) :
    rawPrincipalExponents row110028A row110028B row110028hab (primeOfCert (row110028cert j)) = row110028Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row110028A row110028B row110028hab (row110028cert j)
    (row110028hb j) (row110028hr j) (row110028Exponent j)
  · rw [row110028cert_p, row110028norm_scaled]
    fin_cases j <;> norm_num [row110028NormNat, row110028RationalPrime, row110028Exponent]
  · rw [row110028cert_p, row110028norm_scaled]
    fin_cases j <;> norm_num [row110028NormNat, row110028RationalPrime, row110028Exponent]

private theorem row110028RawCoord_injective : Function.Injective row110028RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row110028RawCoord] at hv <;> rfl

private theorem row110028hcoord : Function.Injective (fun j => (row110028cert j).original) := by
  intro j l h
  apply row110028RawCoord_injective
  rw [← row110028cert_original j, ← row110028cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row110028RationalPrime_injective : Function.Injective row110028RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row110028RationalPrime] at h <;> rfl

private theorem row110028selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row110028cert j)) := by
  intro j l h
  apply row110028RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row110028cert_p] using ha

private theorem row110028cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row110028NormNat) :
    SmallNine p ∨ ∃ j, p = (row110028cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 41 ∨
      p = 101 ∨
      p = 337 ∨
      p = 1181 ∨
      p = 1847 ∨
      p = 8629 ∨
      p = 16811 ∨
      p = 59107 ∨
      p = 111373 ∨
      p = 215863 ∨
      p = 344567 ∨
      p = 577327 ∨
      p = 1051051 := by
    simpa only [
      row110028NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 7) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 41) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 101) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 337) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1181) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1847) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 8629) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 16811) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 59107) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 111373) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 215863) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 344567) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 577327) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1051051) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 41),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 101),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 337),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1181),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1847),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 8629),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 16811),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 59107),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 111373),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 215863),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 344567),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 577327),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1051051), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row110028cert_p]; norm_num [row110028RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row110028cert_p]; norm_num [row110028RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row110028cert_p]; norm_num [row110028RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row110028cert_p]; norm_num [row110028RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row110028cert_p]; norm_num [row110028RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row110028cert_p]; norm_num [row110028RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row110028cert_p]; norm_num [row110028RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row110028cert_p]; norm_num [row110028RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row110028cert_p]; norm_num [row110028RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row110028cert_p]; norm_num [row110028RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row110028cert_p]; norm_num [row110028RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row110028cert_p]; norm_num [row110028RationalPrime]⟩
  · exact Or.inr ⟨12, by rw [row110028cert_p]; norm_num [row110028RationalPrime]⟩

private theorem row110028decode :
    decode 131072 32 (FullData.rowCode 110028) = row110028Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row110028parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row110028cert j))) :
    (rawPrincipalExponents row110028A row110028B row110028hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row110028cert j))
        (fun j => lookup row110028Entries (row110028cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row110028raw_at_cert, finiteExponents_apply_of_injective row110028selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row110028Bad : Fin 9 → Fin 92945 :=
  ![0, 1, 4, 6, 8, 9, 10, 12, 13]
private def row110028BadPrime : Fin 9 → ℕ :=
  ![2, 2, 3, 5, 7, 11, 13, 17, 19]

private theorem row110028Bad_certified (j : Fin 9) :
    (row110028BadPrime j).Prime ∧ below (rawPrime (row110028Bad j)) = row110028BadPrime j ∧
      SmallNine (row110028BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row110028BadPrime], ?_, by norm_num [row110028BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row110028Entries_bound : ∀ e ∈ row110028Entries, e.1 < 92945 := by
  decide +kernel

private theorem row110028Entries_support : ∀ e ∈ row110028Entries,
    (∃ j, e.1 = (row110028RawCoord j).val) ∨ (∃ j, e.1 = (row110028Bad j).val) := by
  intro e he
  simp only [row110028Entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem row110028small (c : Fin 92945)
    (hc : lookup row110028Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row110028cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row110028Entries row110028RawCoord row110028Bad row110028BadPrime
    row110028Bad_certified row110028Entries_bound row110028Entries_support c hc
  simpa only [row110028cert_original] using hout

/-- Actual localized matrix relation for source row 110028 at residual slot 26. -/
theorem localizedResidualRow110028 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (110028 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row110028A row110028B row110028hab row110028NormNat row110028absNorm_scaled row110028cert row110028hprime row110028hcoord
    row110028hb row110028hr row110028cover (110028 : Fin 149155) row110028Entries row110028decode row110028parity row110028small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 26. -/
theorem certifiedRow_83444 : certifiedRow (83444 : Fin 92618) = (110028 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 26 = 110028
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83444. -/
theorem localizedResidualRow110028_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83444 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83444]
  exact localizedResidualRow110028 χ

assert_axioms_only localizedResidualRow110028
assert_axioms_only certifiedRow_83444
assert_axioms_only localizedResidualRow110028_at_certifiedIndex

#print sig localizedResidualRow110028
#print sig certifiedRow_83444
#print sig localizedResidualRow110028_at_certifiedIndex
#print axioms localizedResidualRow110028
#print axioms certifiedRow_83444
#print axioms localizedResidualRow110028_at_certifiedIndex

end Source110028

end
end Elkies28.K28ResidualRowBatchTwo
