import K28UniformCSRPrincipalRelations
import KrylovData.Tables.ResidualRow
import K28CertifiedRowKernel
import K28ScalarAllIntervals
import K28Audit.AxiomCheck

/-!
# Four literal residual-row localized matrix relations (slots 41--44)

Only source rows 47998, 32431, 138691, 70985 are treated, at certified
positions 83459, 83460, 83461, 83462 respectively.  Each source is the actual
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

namespace Elkies28.K28ResidualRowBatchSix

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

namespace Source47998

/-- Producer values rebuilt from RelationInput.txt line 47999. -/
private def row47998A : ℤ := -3454298236992
private def row47998B : ℤ := 5
private theorem row47998hab : row47998A ≠ 0 ∨ row47998B ≠ 0 :=
  Or.inr (by decide : row47998B ≠ 0)

/-- Exact 21-entry signed-field encoding of actual source row 47998. -/
private def row47998Entries : List Entry :=
  [(0,2), (1,21), (4,6), (6,5), (8,5), (9,3), (10,5), (12,5), (13,3), (35,2), (78,2), (225,2),
    (1417,2), (1539,2), (4954,2), (6216,2), (6457,2), (13686,2), (26570,2), (48655,2), (52577,2)]

/-- Original raw coordinates of the 12 selected root certificates. -/
def row47998RawCoord : Fin 12 → Fin 92945 :=
  ![35, 78, 225, 1417, 1539, 4954, 6216, 6457, 13686, 26570, 48655, 52577]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row47998Datum : Fin 12 → Datum :=
  ![Elkies28.K28R000.datum020, Elkies28.K28R000.datum063, Elkies28.K28R001.datum010,
    Elkies28.K28R007.datum002, Elkies28.K28R007.datum124, Elkies28.K28R024.datum137,
    Elkies28.K28R030.datum199, Elkies28.K28R032.datum040, Elkies28.K28R068.datum069,
    Elkies28.K28Q022.datum353, Elkies28.K28Z001.datum238, Elkies28.K28Z005.datum160]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row47998RationalPrime : Fin 12 → ℕ :=
  ![131, 359, 1213, 11959, 13007, 48989, 62533, 64997, 147703, 307189, 594721, 648341]

/-- Exact absolute ideal norm; the algebraic norm below retains sign 1. -/
private def row47998NormNat : ℕ :=
  2^21 * 3^3 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 *
    19^2 * 131^1 * 359^1 * 1213^1 * 11959^1 * 13007^1 * 48989^1 *
    62533^1 * 64997^1 * 147703^1 * 307189^1 * 594721^1 * 648341^1

private def row47998Integral : 𝓞 K28Cubic.K :=
  (((row47998A * K28Cubic.c1 - row47998B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row47998B : 𝓞 K28Cubic.K) * theta

private theorem row47998Integral_eq_scaled :
    row47998Integral = Elkies28.K28RowSixteen.scaledRaw row47998A row47998B := rfl

private theorem row47998norm_algebraic :
    Algebra.norm ℤ row47998Integral = (row47998NormNat : ℤ) := by
  rw [row47998Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row47998A, row47998B, row47998NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row47998norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row47998A row47998B) = (row47998NormNat : ℤ) := by
  rw [← row47998Integral_eq_scaled]
  exact row47998norm_algebraic

private theorem row47998absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row47998A row47998B}).absNorm =
      row47998NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row47998Integral_eq_scaled, row47998norm_algebraic]
  simp

private theorem row47998datum_rawColumn (j : Fin 12) :
    (row47998Datum j).rawColumn = (row47998RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row47998datum_hcol (j : Fin 12) : (row47998Datum j).rawColumn < 92945 := by
  rw [row47998datum_rawColumn]
  exact (row47998RawCoord j).isLt

private def row47998cert (j : Fin 12) : RootCert :=
  certOfDatum (row47998Datum j) (row47998datum_hcol j)

private theorem row47998cert_original (j : Fin 12) :
    (row47998cert j).original = row47998RawCoord j := by
  apply Fin.ext
  exact row47998datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row47998rawData_at (j : Fin 12) :
    rawData.get (Fin.cast rawData_length.symm (row47998RawCoord j)) =
      K28Column.ofDatum (row47998Datum j) := by
  fin_cases j <;> rfl

private theorem row47998rawPrime_eq (j : Fin 12) :
    rawPrime (row47998RawCoord j) = (row47998Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row47998RawCoord j))).prime = _
  rw [row47998rawData_at]
  rfl

private theorem row47998hprime (j : Fin 12) :
    rawPrime (row47998cert j).original = primeOfCert (row47998cert j) := by
  rw [row47998cert_original, row47998rawPrime_eq]
  exact (primeOfCert_certOfDatum (row47998Datum j) (row47998datum_hcol j)).symm

private theorem row47998datum_prime (j : Fin 12) :
    (row47998Datum j).rationalPrime = row47998RationalPrime j := by
  fin_cases j <;> rfl

private theorem row47998cert_p (j : Fin 12) :
    (row47998cert j).p = row47998RationalPrime j := row47998datum_prime j

private theorem row47998hb (j : Fin 12) : ¬((row47998cert j).p : ℤ) ∣ row47998B := by
  rw [row47998cert_p]
  fin_cases j <;> norm_num [row47998B, row47998RationalPrime]

private theorem row47998hr (j : Fin 12) :
    (row47998A : ZMod (row47998cert j).p) + (row47998B : ZMod (row47998cert j).p) * (row47998cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row47998cert, row47998Datum, certOfDatum, row47998A, row47998B] <;> decide +kernel

private theorem row47998datum_norm_dvd (j : Fin 12) : (row47998Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row47998A row47998B)).natAbs := by
  rw [row47998norm_scaled, row47998datum_prime j]
  fin_cases j <;> norm_num [row47998NormNat, row47998RationalPrime]

private theorem row47998datum_hb (j : Fin 12) :
    ¬((row47998Datum j).rationalPrime : ℤ) ∣ row47998B := row47998hb j

private theorem row47998datum_hr (j : Fin 12) :
    (row47998A : ZMod (row47998Datum j).rationalPrime) +
      (row47998B : ZMod (row47998Datum j).rationalPrime) *
        ((row47998Datum j).rawRoot : ZMod (row47998Datum j).rationalPrime) = 0 := row47998hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row47998datum_mem (j : Fin 12) :
    Elkies28.K28RowSixteen.scaledRaw row47998A row47998B ∈
      (row47998Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row47998A row47998B row47998hab
    (row47998Datum j) (row47998datum_hcol j) (row47998datum_hb j) (row47998datum_hr j) (row47998datum_norm_dvd j)

private def row47998Exponent : Fin 12 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row47998raw_at_cert (j : Fin 12) :
    rawPrincipalExponents row47998A row47998B row47998hab (primeOfCert (row47998cert j)) = row47998Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row47998A row47998B row47998hab (row47998cert j)
    (row47998hb j) (row47998hr j) (row47998Exponent j)
  · rw [row47998cert_p, row47998norm_scaled]
    fin_cases j <;> norm_num [row47998NormNat, row47998RationalPrime, row47998Exponent]
  · rw [row47998cert_p, row47998norm_scaled]
    fin_cases j <;> norm_num [row47998NormNat, row47998RationalPrime, row47998Exponent]

private theorem row47998RawCoord_injective : Function.Injective row47998RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row47998RawCoord] at hv <;> rfl

private theorem row47998hcoord : Function.Injective (fun j => (row47998cert j).original) := by
  intro j l h
  apply row47998RawCoord_injective
  rw [← row47998cert_original j, ← row47998cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row47998RationalPrime_injective : Function.Injective row47998RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row47998RationalPrime] at h <;> rfl

private theorem row47998selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row47998cert j)) := by
  intro j l h
  apply row47998RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row47998cert_p] using ha

private theorem row47998cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row47998NormNat) :
    SmallNine p ∨ ∃ j, p = (row47998cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 131 ∨
      p = 359 ∨
      p = 1213 ∨
      p = 11959 ∨
      p = 13007 ∨
      p = 48989 ∨
      p = 62533 ∨
      p = 64997 ∨
      p = 147703 ∨
      p = 307189 ∨
      p = 594721 ∨
      p = 648341 := by
    simpa only [
      row47998NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 3) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 7) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 131) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 359) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1213) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11959) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13007) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 48989) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 62533) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 64997) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 147703) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 307189) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 594721) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 648341) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 131),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 359),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1213),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11959),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13007),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 48989),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 62533),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 64997),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 147703),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 307189),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 594721),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 648341), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row47998cert_p]; norm_num [row47998RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row47998cert_p]; norm_num [row47998RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row47998cert_p]; norm_num [row47998RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row47998cert_p]; norm_num [row47998RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row47998cert_p]; norm_num [row47998RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row47998cert_p]; norm_num [row47998RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row47998cert_p]; norm_num [row47998RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row47998cert_p]; norm_num [row47998RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row47998cert_p]; norm_num [row47998RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row47998cert_p]; norm_num [row47998RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row47998cert_p]; norm_num [row47998RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row47998cert_p]; norm_num [row47998RationalPrime]⟩

private theorem row47998decode :
    decode 131072 32 (FullData.rowCode 47998) = row47998Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row47998parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row47998cert j))) :
    (rawPrincipalExponents row47998A row47998B row47998hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row47998cert j))
        (fun j => lookup row47998Entries (row47998cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row47998raw_at_cert, finiteExponents_apply_of_injective row47998selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row47998Bad : Fin 9 → Fin 92945 :=
  ![0, 1, 4, 6, 8, 9, 10, 12, 13]
private def row47998BadPrime : Fin 9 → ℕ :=
  ![2, 2, 3, 5, 7, 11, 13, 17, 19]

private theorem row47998Bad_certified (j : Fin 9) :
    (row47998BadPrime j).Prime ∧ below (rawPrime (row47998Bad j)) = row47998BadPrime j ∧
      SmallNine (row47998BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row47998BadPrime], ?_, by norm_num [row47998BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row47998Entries_bound : ∀ e ∈ row47998Entries, e.1 < 92945 := by
  decide +kernel

private theorem row47998Entries_support : ∀ e ∈ row47998Entries,
    (∃ j, e.1 = (row47998RawCoord j).val) ∨ (∃ j, e.1 = (row47998Bad j).val) := by
  intro e he
  simp only [row47998Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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

private theorem row47998small (c : Fin 92945)
    (hc : lookup row47998Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row47998cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row47998Entries row47998RawCoord row47998Bad row47998BadPrime
    row47998Bad_certified row47998Entries_bound row47998Entries_support c hc
  simpa only [row47998cert_original] using hout

/-- Actual localized matrix relation for source row 47998 at residual slot 41. -/
theorem localizedResidualRow47998 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (47998 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row47998A row47998B row47998hab row47998NormNat row47998absNorm_scaled row47998cert row47998hprime row47998hcoord
    row47998hb row47998hr row47998cover (47998 : Fin 149155) row47998Entries row47998decode row47998parity row47998small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 41. -/
theorem certifiedRow_83459 : certifiedRow (83459 : Fin 92618) = (47998 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 41 = 47998
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83459. -/
theorem localizedResidualRow47998_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83459 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83459]
  exact localizedResidualRow47998 χ

assert_axioms_only localizedResidualRow47998
assert_axioms_only certifiedRow_83459
assert_axioms_only localizedResidualRow47998_at_certifiedIndex

#print sig localizedResidualRow47998
#print sig certifiedRow_83459
#print sig localizedResidualRow47998_at_certifiedIndex
#print axioms localizedResidualRow47998
#print axioms certifiedRow_83459
#print axioms localizedResidualRow47998_at_certifiedIndex

end Source47998

namespace Source32431

/-- Producer values rebuilt from RelationInput.txt line 32432. -/
private def row32431A : ℤ := -6734254757251
private def row32431B : ℤ := 1
private theorem row32431hab : row32431A ≠ 0 ∨ row32431B ≠ 0 :=
  Or.inr (by decide : row32431B ≠ 0)

/-- Exact 22-entry signed-field encoding of actual source row 32431. -/
private def row32431Entries : List Entry :=
  [(1,21), (2,4), (5,2), (6,7), (8,5), (9,3), (10,5), (12,5), (13,3), (19,2), (52,2), (54,2),
    (216,2), (298,2), (730,2), (812,2), (4308,2), (4601,2), (13569,2), (28569,2), (48131,2),
    (70659,2)]

/-- Original raw coordinates of the 13 selected root certificates. -/
def row32431RawCoord : Fin 13 → Fin 92945 :=
  ![19, 52, 54, 216, 298, 730, 812, 4308, 4601, 13569, 28569, 48131, 70659]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row32431Datum : Fin 13 → Datum :=
  ![Elkies28.K28R000.datum004, Elkies28.K28R000.datum037, Elkies28.K28R000.datum039,
    Elkies28.K28R001.datum001, Elkies28.K28R001.datum083, Elkies28.K28R003.datum115,
    Elkies28.K28R003.datum197, Elkies28.K28R021.datum093, Elkies28.K28R022.datum186,
    Elkies28.K28R067.datum152, Elkies28.K28Q027.datum352, Elkies28.K28Z000.datum714,
    Elkies28.K28Z023.datum242]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row32431RationalPrime : Fin 13 → ℕ :=
  ![41, 229, 251, 1163, 1847, 5657, 6299, 41903, 45233, 146221, 332069, 587623, 893117]

/-- Exact absolute ideal norm; the algebraic norm below retains sign -1. -/
private def row32431NormNat : ℕ :=
  2^20 * 3^2 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 *
    19^2 * 41^1 * 229^1 * 251^1 * 1163^1 * 1847^1 * 5657^1 *
    6299^1 * 41903^1 * 45233^1 * 146221^1 * 332069^1 * 587623^1 * 893117^1

private def row32431Integral : 𝓞 K28Cubic.K :=
  (((row32431A * K28Cubic.c1 - row32431B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row32431B : 𝓞 K28Cubic.K) * theta

private theorem row32431Integral_eq_scaled :
    row32431Integral = Elkies28.K28RowSixteen.scaledRaw row32431A row32431B := rfl

private theorem row32431norm_algebraic :
    Algebra.norm ℤ row32431Integral = -(row32431NormNat : ℤ) := by
  rw [row32431Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row32431A, row32431B, row32431NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row32431norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row32431A row32431B) = -(row32431NormNat : ℤ) := by
  rw [← row32431Integral_eq_scaled]
  exact row32431norm_algebraic

private theorem row32431absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row32431A row32431B}).absNorm =
      row32431NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row32431Integral_eq_scaled, row32431norm_algebraic]
  simp

private theorem row32431datum_rawColumn (j : Fin 13) :
    (row32431Datum j).rawColumn = (row32431RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row32431datum_hcol (j : Fin 13) : (row32431Datum j).rawColumn < 92945 := by
  rw [row32431datum_rawColumn]
  exact (row32431RawCoord j).isLt

private def row32431cert (j : Fin 13) : RootCert :=
  certOfDatum (row32431Datum j) (row32431datum_hcol j)

private theorem row32431cert_original (j : Fin 13) :
    (row32431cert j).original = row32431RawCoord j := by
  apply Fin.ext
  exact row32431datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row32431rawData_at (j : Fin 13) :
    rawData.get (Fin.cast rawData_length.symm (row32431RawCoord j)) =
      K28Column.ofDatum (row32431Datum j) := by
  fin_cases j <;> rfl

private theorem row32431rawPrime_eq (j : Fin 13) :
    rawPrime (row32431RawCoord j) = (row32431Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row32431RawCoord j))).prime = _
  rw [row32431rawData_at]
  rfl

private theorem row32431hprime (j : Fin 13) :
    rawPrime (row32431cert j).original = primeOfCert (row32431cert j) := by
  rw [row32431cert_original, row32431rawPrime_eq]
  exact (primeOfCert_certOfDatum (row32431Datum j) (row32431datum_hcol j)).symm

private theorem row32431datum_prime (j : Fin 13) :
    (row32431Datum j).rationalPrime = row32431RationalPrime j := by
  fin_cases j <;> rfl

private theorem row32431cert_p (j : Fin 13) :
    (row32431cert j).p = row32431RationalPrime j := row32431datum_prime j

private theorem row32431hb (j : Fin 13) : ¬((row32431cert j).p : ℤ) ∣ row32431B := by
  rw [row32431cert_p]
  fin_cases j <;> norm_num [row32431B, row32431RationalPrime]

private theorem row32431hr (j : Fin 13) :
    (row32431A : ZMod (row32431cert j).p) + (row32431B : ZMod (row32431cert j).p) * (row32431cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row32431cert, row32431Datum, certOfDatum, row32431A, row32431B] <;> decide +kernel

private theorem row32431datum_norm_dvd (j : Fin 13) : (row32431Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row32431A row32431B)).natAbs := by
  rw [row32431norm_scaled, row32431datum_prime j]
  fin_cases j <;> norm_num [row32431NormNat, row32431RationalPrime]

private theorem row32431datum_hb (j : Fin 13) :
    ¬((row32431Datum j).rationalPrime : ℤ) ∣ row32431B := row32431hb j

private theorem row32431datum_hr (j : Fin 13) :
    (row32431A : ZMod (row32431Datum j).rationalPrime) +
      (row32431B : ZMod (row32431Datum j).rationalPrime) *
        ((row32431Datum j).rawRoot : ZMod (row32431Datum j).rationalPrime) = 0 := row32431hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row32431datum_mem (j : Fin 13) :
    Elkies28.K28RowSixteen.scaledRaw row32431A row32431B ∈
      (row32431Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row32431A row32431B row32431hab
    (row32431Datum j) (row32431datum_hcol j) (row32431datum_hb j) (row32431datum_hr j) (row32431datum_norm_dvd j)

private def row32431Exponent : Fin 13 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row32431raw_at_cert (j : Fin 13) :
    rawPrincipalExponents row32431A row32431B row32431hab (primeOfCert (row32431cert j)) = row32431Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row32431A row32431B row32431hab (row32431cert j)
    (row32431hb j) (row32431hr j) (row32431Exponent j)
  · rw [row32431cert_p, row32431norm_scaled]
    fin_cases j <;> norm_num [row32431NormNat, row32431RationalPrime, row32431Exponent]
  · rw [row32431cert_p, row32431norm_scaled]
    fin_cases j <;> norm_num [row32431NormNat, row32431RationalPrime, row32431Exponent]

private theorem row32431RawCoord_injective : Function.Injective row32431RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row32431RawCoord] at hv <;> rfl

private theorem row32431hcoord : Function.Injective (fun j => (row32431cert j).original) := by
  intro j l h
  apply row32431RawCoord_injective
  rw [← row32431cert_original j, ← row32431cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row32431RationalPrime_injective : Function.Injective row32431RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row32431RationalPrime] at h <;> rfl

private theorem row32431selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row32431cert j)) := by
  intro j l h
  apply row32431RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row32431cert_p] using ha

private theorem row32431cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row32431NormNat) :
    SmallNine p ∨ ∃ j, p = (row32431cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 41 ∨
      p = 229 ∨
      p = 251 ∨
      p = 1163 ∨
      p = 1847 ∨
      p = 5657 ∨
      p = 6299 ∨
      p = 41903 ∨
      p = 45233 ∨
      p = 146221 ∨
      p = 332069 ∨
      p = 587623 ∨
      p = 893117 := by
    simpa only [
      row32431NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 20) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 7) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 41) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 229) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 251) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1163) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1847) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5657) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 6299) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 41903) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 45233) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 146221) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 332069) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 587623) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 893117) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 41),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 229),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 251),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1163),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1847),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5657),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 6299),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 41903),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 45233),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 146221),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 332069),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 587623),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 893117), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row32431cert_p]; norm_num [row32431RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row32431cert_p]; norm_num [row32431RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row32431cert_p]; norm_num [row32431RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row32431cert_p]; norm_num [row32431RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row32431cert_p]; norm_num [row32431RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row32431cert_p]; norm_num [row32431RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row32431cert_p]; norm_num [row32431RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row32431cert_p]; norm_num [row32431RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row32431cert_p]; norm_num [row32431RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row32431cert_p]; norm_num [row32431RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row32431cert_p]; norm_num [row32431RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row32431cert_p]; norm_num [row32431RationalPrime]⟩
  · exact Or.inr ⟨12, by rw [row32431cert_p]; norm_num [row32431RationalPrime]⟩

private theorem row32431decode :
    decode 131072 32 (FullData.rowCode 32431) = row32431Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row32431parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row32431cert j))) :
    (rawPrincipalExponents row32431A row32431B row32431hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row32431cert j))
        (fun j => lookup row32431Entries (row32431cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row32431raw_at_cert, finiteExponents_apply_of_injective row32431selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row32431Bad : Fin 9 → Fin 92945 :=
  ![1, 2, 5, 6, 8, 9, 10, 12, 13]
private def row32431BadPrime : Fin 9 → ℕ :=
  ![2, 3, 5, 5, 7, 11, 13, 17, 19]

private theorem row32431Bad_certified (j : Fin 9) :
    (row32431BadPrime j).Prime ∧ below (rawPrime (row32431Bad j)) = row32431BadPrime j ∧
      SmallNine (row32431BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row32431BadPrime], ?_, by norm_num [row32431BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row32431Entries_bound : ∀ e ∈ row32431Entries, e.1 < 92945 := by
  decide +kernel

private theorem row32431Entries_support : ∀ e ∈ row32431Entries,
    (∃ j, e.1 = (row32431RawCoord j).val) ∨ (∃ j, e.1 = (row32431Bad j).val) := by
  intro e he
  simp only [row32431Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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

private theorem row32431small (c : Fin 92945)
    (hc : lookup row32431Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row32431cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row32431Entries row32431RawCoord row32431Bad row32431BadPrime
    row32431Bad_certified row32431Entries_bound row32431Entries_support c hc
  simpa only [row32431cert_original] using hout

/-- Actual localized matrix relation for source row 32431 at residual slot 42. -/
theorem localizedResidualRow32431 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (32431 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row32431A row32431B row32431hab row32431NormNat row32431absNorm_scaled row32431cert row32431hprime row32431hcoord
    row32431hb row32431hr row32431cover (32431 : Fin 149155) row32431Entries row32431decode row32431parity row32431small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 42. -/
theorem certifiedRow_83460 : certifiedRow (83460 : Fin 92618) = (32431 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 42 = 32431
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83460. -/
theorem localizedResidualRow32431_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83460 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83460]
  exact localizedResidualRow32431 χ

assert_axioms_only localizedResidualRow32431
assert_axioms_only certifiedRow_83460
assert_axioms_only localizedResidualRow32431_at_certifiedIndex

#print sig localizedResidualRow32431
#print sig certifiedRow_83460
#print sig localizedResidualRow32431_at_certifiedIndex
#print axioms localizedResidualRow32431
#print axioms certifiedRow_83460
#print axioms localizedResidualRow32431_at_certifiedIndex

end Source32431

namespace Source70985

/-- Producer values rebuilt from RelationInput.txt line 70986. -/
private def row70985A : ℤ := 909955846285
private def row70985B : ℤ := 1
private theorem row70985hab : row70985A ≠ 0 ∨ row70985B ≠ 0 :=
  Or.inr (by decide : row70985B ≠ 0)

/-- Exact 20-entry signed-field encoding of actual source row 70985. -/
private def row70985Entries : List Entry :=
  [(1,21), (3,2), (6,7), (8,5), (9,3), (10,5), (12,5), (13,3), (28,2), (102,2), (354,2), (400,2),
    (848,2), (2436,2), (14291,2), (18538,2), (26183,2), (26509,2), (27662,2), (37390,2)]

/-- Original raw coordinates of the 12 selected root certificates. -/
def row70985RawCoord : Fin 12 → Fin 92945 :=
  ![28, 102, 354, 400, 848, 2436, 14291, 18538, 26183, 26509, 27662, 37390]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row70985Datum : Fin 12 → Datum :=
  ![Elkies28.K28R000.datum013, Elkies28.K28R000.datum087, Elkies28.K28R001.datum139,
    Elkies28.K28R001.datum185, Elkies28.K28R004.datum033, Elkies28.K28R012.datum021,
    Elkies28.K28R071.datum074, Elkies28.K28Q002.datum321, Elkies28.K28Q021.datum366,
    Elkies28.K28Q022.datum292, Elkies28.K28Q025.datum245, Elkies28.K28Q049.datum373]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row70985RationalPrime : Fin 12 → ℕ :=
  ![89, 541, 2357, 2767, 6577, 21757, 154523, 206651, 302191, 306511, 320267, 446717]

/-- Exact absolute ideal norm; the algebraic norm below retains sign 1. -/
private def row70985NormNat : ℕ :=
  2^20 * 3^1 * 5^6 * 7^4 * 11^2 * 13^4 * 17^4 *
    19^2 * 89^1 * 541^1 * 2357^1 * 2767^1 * 6577^1 * 21757^1 *
    154523^1 * 206651^1 * 302191^1 * 306511^1 * 320267^1 * 446717^1

private def row70985Integral : 𝓞 K28Cubic.K :=
  (((row70985A * K28Cubic.c1 - row70985B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row70985B : 𝓞 K28Cubic.K) * theta

private theorem row70985Integral_eq_scaled :
    row70985Integral = Elkies28.K28RowSixteen.scaledRaw row70985A row70985B := rfl

private theorem row70985norm_algebraic :
    Algebra.norm ℤ row70985Integral = (row70985NormNat : ℤ) := by
  rw [row70985Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row70985A, row70985B, row70985NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row70985norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row70985A row70985B) = (row70985NormNat : ℤ) := by
  rw [← row70985Integral_eq_scaled]
  exact row70985norm_algebraic

private theorem row70985absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row70985A row70985B}).absNorm =
      row70985NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row70985Integral_eq_scaled, row70985norm_algebraic]
  simp

private theorem row70985datum_rawColumn (j : Fin 12) :
    (row70985Datum j).rawColumn = (row70985RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row70985datum_hcol (j : Fin 12) : (row70985Datum j).rawColumn < 92945 := by
  rw [row70985datum_rawColumn]
  exact (row70985RawCoord j).isLt

private def row70985cert (j : Fin 12) : RootCert :=
  certOfDatum (row70985Datum j) (row70985datum_hcol j)

private theorem row70985cert_original (j : Fin 12) :
    (row70985cert j).original = row70985RawCoord j := by
  apply Fin.ext
  exact row70985datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row70985rawData_at (j : Fin 12) :
    rawData.get (Fin.cast rawData_length.symm (row70985RawCoord j)) =
      K28Column.ofDatum (row70985Datum j) := by
  fin_cases j <;> rfl

private theorem row70985rawPrime_eq (j : Fin 12) :
    rawPrime (row70985RawCoord j) = (row70985Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row70985RawCoord j))).prime = _
  rw [row70985rawData_at]
  rfl

private theorem row70985hprime (j : Fin 12) :
    rawPrime (row70985cert j).original = primeOfCert (row70985cert j) := by
  rw [row70985cert_original, row70985rawPrime_eq]
  exact (primeOfCert_certOfDatum (row70985Datum j) (row70985datum_hcol j)).symm

private theorem row70985datum_prime (j : Fin 12) :
    (row70985Datum j).rationalPrime = row70985RationalPrime j := by
  fin_cases j <;> rfl

private theorem row70985cert_p (j : Fin 12) :
    (row70985cert j).p = row70985RationalPrime j := row70985datum_prime j

private theorem row70985hb (j : Fin 12) : ¬((row70985cert j).p : ℤ) ∣ row70985B := by
  rw [row70985cert_p]
  fin_cases j <;> norm_num [row70985B, row70985RationalPrime]

private theorem row70985hr (j : Fin 12) :
    (row70985A : ZMod (row70985cert j).p) + (row70985B : ZMod (row70985cert j).p) * (row70985cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row70985cert, row70985Datum, certOfDatum, row70985A, row70985B] <;> decide +kernel

private theorem row70985datum_norm_dvd (j : Fin 12) : (row70985Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row70985A row70985B)).natAbs := by
  rw [row70985norm_scaled, row70985datum_prime j]
  fin_cases j <;> norm_num [row70985NormNat, row70985RationalPrime]

private theorem row70985datum_hb (j : Fin 12) :
    ¬((row70985Datum j).rationalPrime : ℤ) ∣ row70985B := row70985hb j

private theorem row70985datum_hr (j : Fin 12) :
    (row70985A : ZMod (row70985Datum j).rationalPrime) +
      (row70985B : ZMod (row70985Datum j).rationalPrime) *
        ((row70985Datum j).rawRoot : ZMod (row70985Datum j).rationalPrime) = 0 := row70985hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row70985datum_mem (j : Fin 12) :
    Elkies28.K28RowSixteen.scaledRaw row70985A row70985B ∈
      (row70985Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row70985A row70985B row70985hab
    (row70985Datum j) (row70985datum_hcol j) (row70985datum_hb j) (row70985datum_hr j) (row70985datum_norm_dvd j)

private def row70985Exponent : Fin 12 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row70985raw_at_cert (j : Fin 12) :
    rawPrincipalExponents row70985A row70985B row70985hab (primeOfCert (row70985cert j)) = row70985Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row70985A row70985B row70985hab (row70985cert j)
    (row70985hb j) (row70985hr j) (row70985Exponent j)
  · rw [row70985cert_p, row70985norm_scaled]
    fin_cases j <;> norm_num [row70985NormNat, row70985RationalPrime, row70985Exponent]
  · rw [row70985cert_p, row70985norm_scaled]
    fin_cases j <;> norm_num [row70985NormNat, row70985RationalPrime, row70985Exponent]

private theorem row70985RawCoord_injective : Function.Injective row70985RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row70985RawCoord] at hv <;> rfl

private theorem row70985hcoord : Function.Injective (fun j => (row70985cert j).original) := by
  intro j l h
  apply row70985RawCoord_injective
  rw [← row70985cert_original j, ← row70985cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row70985RationalPrime_injective : Function.Injective row70985RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row70985RationalPrime] at h <;> rfl

private theorem row70985selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row70985cert j)) := by
  intro j l h
  apply row70985RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row70985cert_p] using ha

private theorem row70985cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row70985NormNat) :
    SmallNine p ∨ ∃ j, p = (row70985cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 89 ∨
      p = 541 ∨
      p = 2357 ∨
      p = 2767 ∨
      p = 6577 ∨
      p = 21757 ∨
      p = 154523 ∨
      p = 206651 ∨
      p = 302191 ∨
      p = 306511 ∨
      p = 320267 ∨
      p = 446717 := by
    simpa only [
      row70985NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 20) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 6) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 89) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 541) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 2357) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 2767) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 6577) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 21757) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 154523) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 206651) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 302191) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 306511) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 320267) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 446717) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 89),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 541),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2357),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2767),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 6577),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 21757),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 154523),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 206651),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 302191),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 306511),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 320267),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 446717), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row70985cert_p]; norm_num [row70985RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row70985cert_p]; norm_num [row70985RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row70985cert_p]; norm_num [row70985RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row70985cert_p]; norm_num [row70985RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row70985cert_p]; norm_num [row70985RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row70985cert_p]; norm_num [row70985RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row70985cert_p]; norm_num [row70985RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row70985cert_p]; norm_num [row70985RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row70985cert_p]; norm_num [row70985RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row70985cert_p]; norm_num [row70985RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row70985cert_p]; norm_num [row70985RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row70985cert_p]; norm_num [row70985RationalPrime]⟩

private theorem row70985decode :
    decode 131072 32 (FullData.rowCode 70985) = row70985Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row70985parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row70985cert j))) :
    (rawPrincipalExponents row70985A row70985B row70985hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row70985cert j))
        (fun j => lookup row70985Entries (row70985cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row70985raw_at_cert, finiteExponents_apply_of_injective row70985selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row70985Bad : Fin 8 → Fin 92945 :=
  ![1, 3, 6, 8, 9, 10, 12, 13]
private def row70985BadPrime : Fin 8 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19]

private theorem row70985Bad_certified (j : Fin 8) :
    (row70985BadPrime j).Prime ∧ below (rawPrime (row70985Bad j)) = row70985BadPrime j ∧
      SmallNine (row70985BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row70985BadPrime], ?_, by norm_num [row70985BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row70985Entries_bound : ∀ e ∈ row70985Entries, e.1 < 92945 := by
  decide +kernel

private theorem row70985Entries_support : ∀ e ∈ row70985Entries,
    (∃ j, e.1 = (row70985RawCoord j).val) ∨ (∃ j, e.1 = (row70985Bad j).val) := by
  intro e he
  simp only [row70985Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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

private theorem row70985small (c : Fin 92945)
    (hc : lookup row70985Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row70985cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row70985Entries row70985RawCoord row70985Bad row70985BadPrime
    row70985Bad_certified row70985Entries_bound row70985Entries_support c hc
  simpa only [row70985cert_original] using hout

/-- Actual localized matrix relation for source row 70985 at residual slot 44. -/
theorem localizedResidualRow70985 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (70985 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row70985A row70985B row70985hab row70985NormNat row70985absNorm_scaled row70985cert row70985hprime row70985hcoord
    row70985hb row70985hr row70985cover (70985 : Fin 149155) row70985Entries row70985decode row70985parity row70985small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 44. -/
theorem certifiedRow_83462 : certifiedRow (83462 : Fin 92618) = (70985 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 44 = 70985
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83462. -/
theorem localizedResidualRow70985_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83462 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83462]
  exact localizedResidualRow70985 χ

assert_axioms_only localizedResidualRow70985
assert_axioms_only certifiedRow_83462
assert_axioms_only localizedResidualRow70985_at_certifiedIndex

#print sig localizedResidualRow70985
#print sig certifiedRow_83462
#print sig localizedResidualRow70985_at_certifiedIndex
#print axioms localizedResidualRow70985
#print axioms certifiedRow_83462
#print axioms localizedResidualRow70985_at_certifiedIndex

end Source70985

namespace Source138691

/-- This literal source is in the established scalar tail, so its existing direct
scalar row theorem applies; no non-scalar `b ≠ 0` or norm certificate is claimed. -/
theorem localizedResidualRow138691 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (138691 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_coordinate_of_row χ (138691 : Fin 149155)
    (Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows (138691 : Fin 149155) (by decide +kernel))

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 43. -/
theorem certifiedRow_83461 : certifiedRow (83461 : Fin 92618) = (138691 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 43 = 138691
  decide +kernel

/-- Transport of the actual scalar row equation to literal certified position 83461. -/
theorem localizedResidualRow138691_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83461 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83461]
  exact localizedResidualRow138691 χ

assert_axioms_only localizedResidualRow138691
assert_axioms_only certifiedRow_83461
assert_axioms_only localizedResidualRow138691_at_certifiedIndex

#print sig localizedResidualRow138691
#print sig certifiedRow_83461
#print sig localizedResidualRow138691_at_certifiedIndex
#print axioms localizedResidualRow138691
#print axioms certifiedRow_83461
#print axioms localizedResidualRow138691_at_certifiedIndex

end Source138691

end
end Elkies28.K28ResidualRowBatchSix
