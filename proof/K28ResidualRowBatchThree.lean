import K28UniformCSRPrincipalRelations
import KrylovData.Tables.ResidualRow
import K28CertifiedRowKernel
import K28Audit.AxiomCheck

/-!
# Four literal residual-row localized matrix relations (slots 27--30)

Only source rows 84352, 105124, 99399 and 32615 are treated, at certified
positions 83445, 83446, 83447 and 83448 respectively.  The proofs use actual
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

namespace Elkies28.K28ResidualRowBatchThree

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

namespace Source84352

/-- Producer values rebuilt from RelationInput.txt line 84353. -/
private def row84352A : ℤ := 3206250703175
private def row84352B : ℤ := 4
private theorem row84352hab : row84352A ≠ 0 ∨ row84352B ≠ 0 :=
  Or.inr (by decide : row84352B ≠ 0)

/-- Exact 20-entry signed-field encoding of actual source row 84352. -/
private def row84352Entries : List Entry :=
  [(1,17), (2,2), (6,7), (8,5), (9,3), (10,5), (11,2), (12,5), (13,3), (92,2), (232,2), (645,2),
    (1924,2), (3329,2), (11424,2), (13925,2), (60382,2), (76893,2), (77721,2), (78730,2)]

/-- Original raw coordinates of the 11 selected root certificates. -/
def row84352RawCoord : Fin 11 → Fin 92945 :=
  ![92, 232, 645, 1924, 3329, 11424, 13925, 60382, 76893, 77721, 78730]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row84352Datum : Fin 11 → Datum :=
  ![Elkies28.K28R000.datum077, Elkies28.K28R001.datum017, Elkies28.K28R003.datum030,
    Elkies28.K28R009.datum109, Elkies28.K28R016.datum114, Elkies28.K28R057.datum007,
    Elkies28.K28R069.datum108, Elkies28.K28Z012.datum965, Elkies28.K28Z029.datum476,
    Elkies28.K28Z030.datum304, Elkies28.K28Z031.datum313]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row84352RationalPrime : Fin 11 → ℕ :=
  ![433, 1259, 4903, 16661, 31327, 121139, 150197, 755081, 978427, 989467, 1003631]

/-- Exact absolute ideal norm; the algebraic norm below retains sign 1. -/
private def row84352NormNat : ℕ :=
  2^22 * 3^1 * 5^6 * 7^4 * 11^2 * 13^4 * 17^5 *
    19^2 * 433^1 * 1259^1 * 4903^1 * 16661^1 * 31327^1 * 121139^1 *
    150197^1 * 755081^1 * 978427^1 * 989467^1 * 1003631^1

private def row84352Integral : 𝓞 K28Cubic.K :=
  (((row84352A * K28Cubic.c1 - row84352B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row84352B : 𝓞 K28Cubic.K) * theta

private theorem row84352Integral_eq_scaled :
    row84352Integral = Elkies28.K28RowSixteen.scaledRaw row84352A row84352B := rfl

private theorem row84352norm_algebraic :
    Algebra.norm ℤ row84352Integral = (row84352NormNat : ℤ) := by
  rw [row84352Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row84352A, row84352B, row84352NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row84352norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row84352A row84352B) = (row84352NormNat : ℤ) := by
  rw [← row84352Integral_eq_scaled]
  exact row84352norm_algebraic

private theorem row84352absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row84352A row84352B}).absNorm =
      row84352NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row84352Integral_eq_scaled, row84352norm_algebraic]
  simp

private theorem row84352datum_rawColumn (j : Fin 11) :
    (row84352Datum j).rawColumn = (row84352RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row84352datum_hcol (j : Fin 11) : (row84352Datum j).rawColumn < 92945 := by
  rw [row84352datum_rawColumn]
  exact (row84352RawCoord j).isLt

private def row84352cert (j : Fin 11) : RootCert :=
  certOfDatum (row84352Datum j) (row84352datum_hcol j)

private theorem row84352cert_original (j : Fin 11) :
    (row84352cert j).original = row84352RawCoord j := by
  apply Fin.ext
  exact row84352datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row84352rawData_at (j : Fin 11) :
    rawData.get (Fin.cast rawData_length.symm (row84352RawCoord j)) =
      K28Column.ofDatum (row84352Datum j) := by
  fin_cases j <;> rfl

private theorem row84352rawPrime_eq (j : Fin 11) :
    rawPrime (row84352RawCoord j) = (row84352Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row84352RawCoord j))).prime = _
  rw [row84352rawData_at]
  rfl

private theorem row84352hprime (j : Fin 11) :
    rawPrime (row84352cert j).original = primeOfCert (row84352cert j) := by
  rw [row84352cert_original, row84352rawPrime_eq]
  exact (primeOfCert_certOfDatum (row84352Datum j) (row84352datum_hcol j)).symm

private theorem row84352datum_prime (j : Fin 11) :
    (row84352Datum j).rationalPrime = row84352RationalPrime j := by
  fin_cases j <;> rfl

private theorem row84352cert_p (j : Fin 11) :
    (row84352cert j).p = row84352RationalPrime j := row84352datum_prime j

private theorem row84352hb (j : Fin 11) : ¬((row84352cert j).p : ℤ) ∣ row84352B := by
  rw [row84352cert_p]
  fin_cases j <;> norm_num [row84352B, row84352RationalPrime]

private theorem row84352hr (j : Fin 11) :
    (row84352A : ZMod (row84352cert j).p) + (row84352B : ZMod (row84352cert j).p) * (row84352cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row84352cert, row84352Datum, certOfDatum, row84352A, row84352B] <;> decide +kernel

private theorem row84352datum_norm_dvd (j : Fin 11) : (row84352Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row84352A row84352B)).natAbs := by
  rw [row84352norm_scaled, row84352datum_prime j]
  fin_cases j <;> norm_num [row84352NormNat, row84352RationalPrime]

private theorem row84352datum_hb (j : Fin 11) :
    ¬((row84352Datum j).rationalPrime : ℤ) ∣ row84352B := row84352hb j

private theorem row84352datum_hr (j : Fin 11) :
    (row84352A : ZMod (row84352Datum j).rationalPrime) +
      (row84352B : ZMod (row84352Datum j).rationalPrime) *
        ((row84352Datum j).rawRoot : ZMod (row84352Datum j).rationalPrime) = 0 := row84352hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row84352datum_mem (j : Fin 11) :
    Elkies28.K28RowSixteen.scaledRaw row84352A row84352B ∈
      (row84352Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row84352A row84352B row84352hab
    (row84352Datum j) (row84352datum_hcol j) (row84352datum_hb j) (row84352datum_hr j) (row84352datum_norm_dvd j)

private def row84352Exponent : Fin 11 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row84352raw_at_cert (j : Fin 11) :
    rawPrincipalExponents row84352A row84352B row84352hab (primeOfCert (row84352cert j)) = row84352Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row84352A row84352B row84352hab (row84352cert j)
    (row84352hb j) (row84352hr j) (row84352Exponent j)
  · rw [row84352cert_p, row84352norm_scaled]
    fin_cases j <;> norm_num [row84352NormNat, row84352RationalPrime, row84352Exponent]
  · rw [row84352cert_p, row84352norm_scaled]
    fin_cases j <;> norm_num [row84352NormNat, row84352RationalPrime, row84352Exponent]

private theorem row84352RawCoord_injective : Function.Injective row84352RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row84352RawCoord] at hv <;> rfl

private theorem row84352hcoord : Function.Injective (fun j => (row84352cert j).original) := by
  intro j l h
  apply row84352RawCoord_injective
  rw [← row84352cert_original j, ← row84352cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row84352RationalPrime_injective : Function.Injective row84352RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row84352RationalPrime] at h <;> rfl

private theorem row84352selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row84352cert j)) := by
  intro j l h
  apply row84352RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row84352cert_p] using ha

private theorem row84352cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row84352NormNat) :
    SmallNine p ∨ ∃ j, p = (row84352cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 433 ∨
      p = 1259 ∨
      p = 4903 ∨
      p = 16661 ∨
      p = 31327 ∨
      p = 121139 ∨
      p = 150197 ∨
      p = 755081 ∨
      p = 978427 ∨
      p = 989467 ∨
      p = 1003631 := by
    simpa only [
      row84352NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 22) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 6) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 5) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 433) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1259) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 4903) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 16661) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 31327) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 121139) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 150197) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 755081) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 978427) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 989467) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1003631) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 433),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1259),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 4903),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 16661),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 31327),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 121139),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 150197),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 755081),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 978427),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 989467),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1003631), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row84352cert_p]; norm_num [row84352RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row84352cert_p]; norm_num [row84352RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row84352cert_p]; norm_num [row84352RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row84352cert_p]; norm_num [row84352RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row84352cert_p]; norm_num [row84352RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row84352cert_p]; norm_num [row84352RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row84352cert_p]; norm_num [row84352RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row84352cert_p]; norm_num [row84352RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row84352cert_p]; norm_num [row84352RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row84352cert_p]; norm_num [row84352RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row84352cert_p]; norm_num [row84352RationalPrime]⟩

private theorem row84352decode :
    decode 131072 32 (FullData.rowCode 84352) = row84352Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row84352parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row84352cert j))) :
    (rawPrincipalExponents row84352A row84352B row84352hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row84352cert j))
        (fun j => lookup row84352Entries (row84352cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row84352raw_at_cert, finiteExponents_apply_of_injective row84352selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row84352Bad : Fin 9 → Fin 92945 :=
  ![1, 2, 6, 8, 9, 10, 11, 12, 13]
private def row84352BadPrime : Fin 9 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 17, 19]

private theorem row84352Bad_certified (j : Fin 9) :
    (row84352BadPrime j).Prime ∧ below (rawPrime (row84352Bad j)) = row84352BadPrime j ∧
      SmallNine (row84352BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row84352BadPrime], ?_, by norm_num [row84352BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row84352Entries_bound : ∀ e ∈ row84352Entries, e.1 < 92945 := by
  decide +kernel

private theorem row84352Entries_support : ∀ e ∈ row84352Entries,
    (∃ j, e.1 = (row84352RawCoord j).val) ∨ (∃ j, e.1 = (row84352Bad j).val) := by
  intro e he
  simp only [row84352Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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

private theorem row84352small (c : Fin 92945)
    (hc : lookup row84352Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row84352cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row84352Entries row84352RawCoord row84352Bad row84352BadPrime
    row84352Bad_certified row84352Entries_bound row84352Entries_support c hc
  simpa only [row84352cert_original] using hout

/-- Actual localized matrix relation for source row 84352 at residual slot 27. -/
theorem localizedResidualRow84352 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (84352 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row84352A row84352B row84352hab row84352NormNat row84352absNorm_scaled row84352cert row84352hprime row84352hcoord
    row84352hb row84352hr row84352cover (84352 : Fin 149155) row84352Entries row84352decode row84352parity row84352small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 27. -/
theorem certifiedRow_83445 : certifiedRow (83445 : Fin 92618) = (84352 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 27 = 84352
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83445. -/
theorem localizedResidualRow84352_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83445 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83445]
  exact localizedResidualRow84352 χ

assert_axioms_only localizedResidualRow84352
assert_axioms_only certifiedRow_83445
assert_axioms_only localizedResidualRow84352_at_certifiedIndex

#print sig localizedResidualRow84352
#print sig certifiedRow_83445
#print sig localizedResidualRow84352_at_certifiedIndex
#print axioms localizedResidualRow84352
#print axioms certifiedRow_83445
#print axioms localizedResidualRow84352_at_certifiedIndex

end Source84352

namespace Source105124

/-- Producer values rebuilt from RelationInput.txt line 105125. -/
private def row105124A : ℤ := 7569138768965
private def row105124B : ℤ := 2
private theorem row105124hab : row105124A ≠ 0 ∨ row105124B ≠ 0 :=
  Or.inr (by decide : row105124B ≠ 0)

/-- Exact 22-entry signed-field encoding of actual source row 105124. -/
private def row105124Entries : List Entry :=
  [(1,19), (3,2), (6,7), (8,5), (9,3), (10,5), (12,5), (13,3), (14,2), (16,2), (23,2), (43,2),
    (49,2), (608,2), (1618,2), (3023,2), (4170,2), (6497,2), (14087,2), (14928,2), (62866,2),
    (86552,2)]

/-- Original raw coordinates of the 13 selected root certificates. -/
def row105124RawCoord : Fin 13 → Fin 92945 :=
  ![16, 23, 43, 49, 608, 1618, 3023, 4170, 6497, 14087, 14928, 62866, 86552]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row105124Datum : Fin 13 → Datum :=
  ![Elkies28.K28R000.datum001, Elkies28.K28R000.datum008, Elkies28.K28R000.datum028,
    Elkies28.K28R000.datum034, Elkies28.K28R002.datum193, Elkies28.K28R008.datum003,
    Elkies28.K28R015.datum008, Elkies28.K28R020.datum155, Elkies28.K28R032.datum080,
    Elkies28.K28R070.datum070, Elkies28.K28R074.datum111, Elkies28.K28Z015.datum449,
    Elkies28.K28Z039.datum135]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row105124RationalPrime : Fin 13 → ℕ :=
  ![31, 59, 163, 211, 4519, 13729, 28081, 40471, 65521, 152039, 162691, 788023, 1111933]

/-- Exact absolute ideal norm; the algebraic norm below retains sign -1. -/
private def row105124NormNat : ℕ :=
  2^21 * 3^1 * 5^6 * 7^4 * 11^2 * 13^4 * 17^4 *
    19^3 * 31^1 * 59^1 * 163^1 * 211^1 * 4519^1 * 13729^1 *
    28081^1 * 40471^1 * 65521^1 * 152039^1 * 162691^1 * 788023^1 * 1111933^1

private def row105124Integral : 𝓞 K28Cubic.K :=
  (((row105124A * K28Cubic.c1 - row105124B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row105124B : 𝓞 K28Cubic.K) * theta

private theorem row105124Integral_eq_scaled :
    row105124Integral = Elkies28.K28RowSixteen.scaledRaw row105124A row105124B := rfl

private theorem row105124norm_algebraic :
    Algebra.norm ℤ row105124Integral = -(row105124NormNat : ℤ) := by
  rw [row105124Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row105124A, row105124B, row105124NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row105124norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row105124A row105124B) = -(row105124NormNat : ℤ) := by
  rw [← row105124Integral_eq_scaled]
  exact row105124norm_algebraic

private theorem row105124absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row105124A row105124B}).absNorm =
      row105124NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row105124Integral_eq_scaled, row105124norm_algebraic]
  simp

private theorem row105124datum_rawColumn (j : Fin 13) :
    (row105124Datum j).rawColumn = (row105124RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row105124datum_hcol (j : Fin 13) : (row105124Datum j).rawColumn < 92945 := by
  rw [row105124datum_rawColumn]
  exact (row105124RawCoord j).isLt

private def row105124cert (j : Fin 13) : RootCert :=
  certOfDatum (row105124Datum j) (row105124datum_hcol j)

private theorem row105124cert_original (j : Fin 13) :
    (row105124cert j).original = row105124RawCoord j := by
  apply Fin.ext
  exact row105124datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row105124rawData_at (j : Fin 13) :
    rawData.get (Fin.cast rawData_length.symm (row105124RawCoord j)) =
      K28Column.ofDatum (row105124Datum j) := by
  fin_cases j <;> rfl

private theorem row105124rawPrime_eq (j : Fin 13) :
    rawPrime (row105124RawCoord j) = (row105124Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row105124RawCoord j))).prime = _
  rw [row105124rawData_at]
  rfl

private theorem row105124hprime (j : Fin 13) :
    rawPrime (row105124cert j).original = primeOfCert (row105124cert j) := by
  rw [row105124cert_original, row105124rawPrime_eq]
  exact (primeOfCert_certOfDatum (row105124Datum j) (row105124datum_hcol j)).symm

private theorem row105124datum_prime (j : Fin 13) :
    (row105124Datum j).rationalPrime = row105124RationalPrime j := by
  fin_cases j <;> rfl

private theorem row105124cert_p (j : Fin 13) :
    (row105124cert j).p = row105124RationalPrime j := row105124datum_prime j

private theorem row105124hb (j : Fin 13) : ¬((row105124cert j).p : ℤ) ∣ row105124B := by
  rw [row105124cert_p]
  fin_cases j <;> norm_num [row105124B, row105124RationalPrime]

private theorem row105124hr (j : Fin 13) :
    (row105124A : ZMod (row105124cert j).p) + (row105124B : ZMod (row105124cert j).p) * (row105124cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row105124cert, row105124Datum, certOfDatum, row105124A, row105124B] <;> decide +kernel

private theorem row105124datum_norm_dvd (j : Fin 13) : (row105124Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row105124A row105124B)).natAbs := by
  rw [row105124norm_scaled, row105124datum_prime j]
  fin_cases j <;> norm_num [row105124NormNat, row105124RationalPrime]

private theorem row105124datum_hb (j : Fin 13) :
    ¬((row105124Datum j).rationalPrime : ℤ) ∣ row105124B := row105124hb j

private theorem row105124datum_hr (j : Fin 13) :
    (row105124A : ZMod (row105124Datum j).rationalPrime) +
      (row105124B : ZMod (row105124Datum j).rationalPrime) *
        ((row105124Datum j).rawRoot : ZMod (row105124Datum j).rationalPrime) = 0 := row105124hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row105124datum_mem (j : Fin 13) :
    Elkies28.K28RowSixteen.scaledRaw row105124A row105124B ∈
      (row105124Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row105124A row105124B row105124hab
    (row105124Datum j) (row105124datum_hcol j) (row105124datum_hb j) (row105124datum_hr j) (row105124datum_norm_dvd j)

private def row105124Exponent : Fin 13 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row105124raw_at_cert (j : Fin 13) :
    rawPrincipalExponents row105124A row105124B row105124hab (primeOfCert (row105124cert j)) = row105124Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row105124A row105124B row105124hab (row105124cert j)
    (row105124hb j) (row105124hr j) (row105124Exponent j)
  · rw [row105124cert_p, row105124norm_scaled]
    fin_cases j <;> norm_num [row105124NormNat, row105124RationalPrime, row105124Exponent]
  · rw [row105124cert_p, row105124norm_scaled]
    fin_cases j <;> norm_num [row105124NormNat, row105124RationalPrime, row105124Exponent]

private theorem row105124RawCoord_injective : Function.Injective row105124RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row105124RawCoord] at hv <;> rfl

private theorem row105124hcoord : Function.Injective (fun j => (row105124cert j).original) := by
  intro j l h
  apply row105124RawCoord_injective
  rw [← row105124cert_original j, ← row105124cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row105124RationalPrime_injective : Function.Injective row105124RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row105124RationalPrime] at h <;> rfl

private theorem row105124selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row105124cert j)) := by
  intro j l h
  apply row105124RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row105124cert_p] using ha

private theorem row105124cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row105124NormNat) :
    SmallNine p ∨ ∃ j, p = (row105124cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 31 ∨
      p = 59 ∨
      p = 163 ∨
      p = 211 ∨
      p = 4519 ∨
      p = 13729 ∨
      p = 28081 ∨
      p = 40471 ∨
      p = 65521 ∨
      p = 152039 ∨
      p = 162691 ∨
      p = 788023 ∨
      p = 1111933 := by
    simpa only [
      row105124NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 6) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 3) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 31) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 59) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 163) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 211) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 4519) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13729) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 28081) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 40471) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 65521) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 152039) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 162691) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 788023) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1111933) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 31),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 59),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 163),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 211),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 4519),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13729),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 28081),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 40471),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 65521),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 152039),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 162691),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 788023),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1111933), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row105124cert_p]; norm_num [row105124RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row105124cert_p]; norm_num [row105124RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row105124cert_p]; norm_num [row105124RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row105124cert_p]; norm_num [row105124RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row105124cert_p]; norm_num [row105124RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row105124cert_p]; norm_num [row105124RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row105124cert_p]; norm_num [row105124RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row105124cert_p]; norm_num [row105124RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row105124cert_p]; norm_num [row105124RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row105124cert_p]; norm_num [row105124RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row105124cert_p]; norm_num [row105124RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row105124cert_p]; norm_num [row105124RationalPrime]⟩
  · exact Or.inr ⟨12, by rw [row105124cert_p]; norm_num [row105124RationalPrime]⟩

private theorem row105124decode :
    decode 131072 32 (FullData.rowCode 105124) = row105124Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row105124parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row105124cert j))) :
    (rawPrincipalExponents row105124A row105124B row105124hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row105124cert j))
        (fun j => lookup row105124Entries (row105124cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row105124raw_at_cert, finiteExponents_apply_of_injective row105124selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row105124Bad : Fin 9 → Fin 92945 :=
  ![1, 3, 6, 8, 9, 10, 12, 13, 14]
private def row105124BadPrime : Fin 9 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19, 19]

private theorem row105124Bad_certified (j : Fin 9) :
    (row105124BadPrime j).Prime ∧ below (rawPrime (row105124Bad j)) = row105124BadPrime j ∧
      SmallNine (row105124BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row105124BadPrime], ?_, by norm_num [row105124BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row105124Entries_bound : ∀ e ∈ row105124Entries, e.1 < 92945 := by
  decide +kernel

private theorem row105124Entries_support : ∀ e ∈ row105124Entries,
    (∃ j, e.1 = (row105124RawCoord j).val) ∨ (∃ j, e.1 = (row105124Bad j).val) := by
  intro e he
  simp only [row105124Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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

private theorem row105124small (c : Fin 92945)
    (hc : lookup row105124Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row105124cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row105124Entries row105124RawCoord row105124Bad row105124BadPrime
    row105124Bad_certified row105124Entries_bound row105124Entries_support c hc
  simpa only [row105124cert_original] using hout

/-- Actual localized matrix relation for source row 105124 at residual slot 28. -/
theorem localizedResidualRow105124 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (105124 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row105124A row105124B row105124hab row105124NormNat row105124absNorm_scaled row105124cert row105124hprime row105124hcoord
    row105124hb row105124hr row105124cover (105124 : Fin 149155) row105124Entries row105124decode row105124parity row105124small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 28. -/
theorem certifiedRow_83446 : certifiedRow (83446 : Fin 92618) = (105124 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 28 = 105124
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83446. -/
theorem localizedResidualRow105124_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83446 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83446]
  exact localizedResidualRow105124 χ

assert_axioms_only localizedResidualRow105124
assert_axioms_only certifiedRow_83446
assert_axioms_only localizedResidualRow105124_at_certifiedIndex

#print sig localizedResidualRow105124
#print sig certifiedRow_83446
#print sig localizedResidualRow105124_at_certifiedIndex
#print axioms localizedResidualRow105124
#print axioms certifiedRow_83446
#print axioms localizedResidualRow105124_at_certifiedIndex

end Source105124

namespace Source99399

/-- Producer values rebuilt from RelationInput.txt line 99400. -/
private def row99399A : ℤ := 6285687050471
private def row99399B : ℤ := 5
private theorem row99399hab : row99399A ≠ 0 ∨ row99399B ≠ 0 :=
  Or.inr (by decide : row99399B ≠ 0)

/-- Exact 21-entry signed-field encoding of actual source row 99399. -/
private def row99399Entries : List Entry :=
  [(1,21), (3,4), (6,5), (8,5), (9,3), (10,5), (12,5), (13,3), (41,2), (94,2), (97,2), (182,2),
    (258,2), (451,2), (714,2), (6726,2), (9939,2), (11898,2), (29510,2), (40851,2), (87656,2)]

/-- Original raw coordinates of the 13 selected root certificates. -/
def row99399RawCoord : Fin 13 → Fin 92945 :=
  ![41, 94, 97, 182, 258, 451, 714, 6726, 9939, 11898, 29510, 40851, 87656]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row99399Datum : Fin 13 → Datum :=
  ![Elkies28.K28R000.datum026, Elkies28.K28R000.datum079, Elkies28.K28R000.datum082,
    Elkies28.K28R000.datum167, Elkies28.K28R001.datum043, Elkies28.K28R002.datum036,
    Elkies28.K28R003.datum099, Elkies28.K28R033.datum109, Elkies28.K28R049.datum122,
    Elkies28.K28R059.datum081, Elkies28.K28Q030.datum093, Elkies28.K28Q058.datum234,
    Elkies28.K28Z040.datum239]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row99399RationalPrime : Fin 13 → ℕ :=
  ![139, 457, 479, 967, 1499, 3209, 5483, 67993, 104323, 126713, 344263, 492397, 1128293]

/-- Exact absolute ideal norm; the algebraic norm below retains sign 1. -/
private def row99399NormNat : ℕ :=
  2^20 * 3^2 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 *
    19^2 * 139^1 * 457^1 * 479^1 * 967^1 * 1499^1 * 3209^1 *
    5483^1 * 67993^1 * 104323^1 * 126713^1 * 344263^1 * 492397^1 * 1128293^1

private def row99399Integral : 𝓞 K28Cubic.K :=
  (((row99399A * K28Cubic.c1 - row99399B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row99399B : 𝓞 K28Cubic.K) * theta

private theorem row99399Integral_eq_scaled :
    row99399Integral = Elkies28.K28RowSixteen.scaledRaw row99399A row99399B := rfl

private theorem row99399norm_algebraic :
    Algebra.norm ℤ row99399Integral = (row99399NormNat : ℤ) := by
  rw [row99399Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row99399A, row99399B, row99399NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row99399norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row99399A row99399B) = (row99399NormNat : ℤ) := by
  rw [← row99399Integral_eq_scaled]
  exact row99399norm_algebraic

private theorem row99399absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row99399A row99399B}).absNorm =
      row99399NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row99399Integral_eq_scaled, row99399norm_algebraic]
  simp

private theorem row99399datum_rawColumn (j : Fin 13) :
    (row99399Datum j).rawColumn = (row99399RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row99399datum_hcol (j : Fin 13) : (row99399Datum j).rawColumn < 92945 := by
  rw [row99399datum_rawColumn]
  exact (row99399RawCoord j).isLt

private def row99399cert (j : Fin 13) : RootCert :=
  certOfDatum (row99399Datum j) (row99399datum_hcol j)

private theorem row99399cert_original (j : Fin 13) :
    (row99399cert j).original = row99399RawCoord j := by
  apply Fin.ext
  exact row99399datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row99399rawData_at (j : Fin 13) :
    rawData.get (Fin.cast rawData_length.symm (row99399RawCoord j)) =
      K28Column.ofDatum (row99399Datum j) := by
  fin_cases j <;> rfl

private theorem row99399rawPrime_eq (j : Fin 13) :
    rawPrime (row99399RawCoord j) = (row99399Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row99399RawCoord j))).prime = _
  rw [row99399rawData_at]
  rfl

private theorem row99399hprime (j : Fin 13) :
    rawPrime (row99399cert j).original = primeOfCert (row99399cert j) := by
  rw [row99399cert_original, row99399rawPrime_eq]
  exact (primeOfCert_certOfDatum (row99399Datum j) (row99399datum_hcol j)).symm

private theorem row99399datum_prime (j : Fin 13) :
    (row99399Datum j).rationalPrime = row99399RationalPrime j := by
  fin_cases j <;> rfl

private theorem row99399cert_p (j : Fin 13) :
    (row99399cert j).p = row99399RationalPrime j := row99399datum_prime j

private theorem row99399hb (j : Fin 13) : ¬((row99399cert j).p : ℤ) ∣ row99399B := by
  rw [row99399cert_p]
  fin_cases j <;> norm_num [row99399B, row99399RationalPrime]

private theorem row99399hr (j : Fin 13) :
    (row99399A : ZMod (row99399cert j).p) + (row99399B : ZMod (row99399cert j).p) * (row99399cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row99399cert, row99399Datum, certOfDatum, row99399A, row99399B] <;> decide +kernel

private theorem row99399datum_norm_dvd (j : Fin 13) : (row99399Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row99399A row99399B)).natAbs := by
  rw [row99399norm_scaled, row99399datum_prime j]
  fin_cases j <;> norm_num [row99399NormNat, row99399RationalPrime]

private theorem row99399datum_hb (j : Fin 13) :
    ¬((row99399Datum j).rationalPrime : ℤ) ∣ row99399B := row99399hb j

private theorem row99399datum_hr (j : Fin 13) :
    (row99399A : ZMod (row99399Datum j).rationalPrime) +
      (row99399B : ZMod (row99399Datum j).rationalPrime) *
        ((row99399Datum j).rawRoot : ZMod (row99399Datum j).rationalPrime) = 0 := row99399hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row99399datum_mem (j : Fin 13) :
    Elkies28.K28RowSixteen.scaledRaw row99399A row99399B ∈
      (row99399Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row99399A row99399B row99399hab
    (row99399Datum j) (row99399datum_hcol j) (row99399datum_hb j) (row99399datum_hr j) (row99399datum_norm_dvd j)

private def row99399Exponent : Fin 13 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row99399raw_at_cert (j : Fin 13) :
    rawPrincipalExponents row99399A row99399B row99399hab (primeOfCert (row99399cert j)) = row99399Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row99399A row99399B row99399hab (row99399cert j)
    (row99399hb j) (row99399hr j) (row99399Exponent j)
  · rw [row99399cert_p, row99399norm_scaled]
    fin_cases j <;> norm_num [row99399NormNat, row99399RationalPrime, row99399Exponent]
  · rw [row99399cert_p, row99399norm_scaled]
    fin_cases j <;> norm_num [row99399NormNat, row99399RationalPrime, row99399Exponent]

private theorem row99399RawCoord_injective : Function.Injective row99399RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row99399RawCoord] at hv <;> rfl

private theorem row99399hcoord : Function.Injective (fun j => (row99399cert j).original) := by
  intro j l h
  apply row99399RawCoord_injective
  rw [← row99399cert_original j, ← row99399cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row99399RationalPrime_injective : Function.Injective row99399RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row99399RationalPrime] at h <;> rfl

private theorem row99399selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row99399cert j)) := by
  intro j l h
  apply row99399RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row99399cert_p] using ha

private theorem row99399cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row99399NormNat) :
    SmallNine p ∨ ∃ j, p = (row99399cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 139 ∨
      p = 457 ∨
      p = 479 ∨
      p = 967 ∨
      p = 1499 ∨
      p = 3209 ∨
      p = 5483 ∨
      p = 67993 ∨
      p = 104323 ∨
      p = 126713 ∨
      p = 344263 ∨
      p = 492397 ∨
      p = 1128293 := by
    simpa only [
      row99399NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 20) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 7) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 139) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 457) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 479) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 967) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1499) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3209) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5483) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 67993) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 104323) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 126713) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 344263) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 492397) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1128293) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 139),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 457),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 479),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 967),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1499),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3209),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5483),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 67993),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 104323),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 126713),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 344263),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 492397),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1128293), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row99399cert_p]; norm_num [row99399RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row99399cert_p]; norm_num [row99399RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row99399cert_p]; norm_num [row99399RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row99399cert_p]; norm_num [row99399RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row99399cert_p]; norm_num [row99399RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row99399cert_p]; norm_num [row99399RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row99399cert_p]; norm_num [row99399RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row99399cert_p]; norm_num [row99399RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row99399cert_p]; norm_num [row99399RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row99399cert_p]; norm_num [row99399RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row99399cert_p]; norm_num [row99399RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row99399cert_p]; norm_num [row99399RationalPrime]⟩
  · exact Or.inr ⟨12, by rw [row99399cert_p]; norm_num [row99399RationalPrime]⟩

private theorem row99399decode :
    decode 131072 32 (FullData.rowCode 99399) = row99399Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row99399parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row99399cert j))) :
    (rawPrincipalExponents row99399A row99399B row99399hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row99399cert j))
        (fun j => lookup row99399Entries (row99399cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row99399raw_at_cert, finiteExponents_apply_of_injective row99399selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row99399Bad : Fin 8 → Fin 92945 :=
  ![1, 3, 6, 8, 9, 10, 12, 13]
private def row99399BadPrime : Fin 8 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19]

private theorem row99399Bad_certified (j : Fin 8) :
    (row99399BadPrime j).Prime ∧ below (rawPrime (row99399Bad j)) = row99399BadPrime j ∧
      SmallNine (row99399BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row99399BadPrime], ?_, by norm_num [row99399BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row99399Entries_bound : ∀ e ∈ row99399Entries, e.1 < 92945 := by
  decide +kernel

private theorem row99399Entries_support : ∀ e ∈ row99399Entries,
    (∃ j, e.1 = (row99399RawCoord j).val) ∨ (∃ j, e.1 = (row99399Bad j).val) := by
  intro e he
  simp only [row99399Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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

private theorem row99399small (c : Fin 92945)
    (hc : lookup row99399Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row99399cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row99399Entries row99399RawCoord row99399Bad row99399BadPrime
    row99399Bad_certified row99399Entries_bound row99399Entries_support c hc
  simpa only [row99399cert_original] using hout

/-- Actual localized matrix relation for source row 99399 at residual slot 29. -/
theorem localizedResidualRow99399 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (99399 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row99399A row99399B row99399hab row99399NormNat row99399absNorm_scaled row99399cert row99399hprime row99399hcoord
    row99399hb row99399hr row99399cover (99399 : Fin 149155) row99399Entries row99399decode row99399parity row99399small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 29. -/
theorem certifiedRow_83447 : certifiedRow (83447 : Fin 92618) = (99399 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 29 = 99399
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83447. -/
theorem localizedResidualRow99399_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83447 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83447]
  exact localizedResidualRow99399 χ

assert_axioms_only localizedResidualRow99399
assert_axioms_only certifiedRow_83447
assert_axioms_only localizedResidualRow99399_at_certifiedIndex

#print sig localizedResidualRow99399
#print sig certifiedRow_83447
#print sig localizedResidualRow99399_at_certifiedIndex
#print axioms localizedResidualRow99399
#print axioms certifiedRow_83447
#print axioms localizedResidualRow99399_at_certifiedIndex

end Source99399

namespace Source32615

/-- Producer values rebuilt from RelationInput.txt line 32616. -/
private def row32615A : ℤ := -6687982885105
private def row32615B : ℤ := 2
private theorem row32615hab : row32615A ≠ 0 ∨ row32615B ≠ 0 :=
  Or.inr (by decide : row32615B ≠ 0)

/-- Exact 21-entry signed-field encoding of actual source row 32615. -/
private def row32615Entries : List Entry :=
  [(1,19), (3,2), (6,7), (8,5), (9,3), (10,5), (12,5), (13,3), (23,2), (37,2), (75,2), (142,2),
    (150,2), (155,2), (3829,2), (7239,2), (8161,2), (43094,2), (43417,2), (54588,2), (73489,2)]

/-- Original raw coordinates of the 13 selected root certificates. -/
def row32615RawCoord : Fin 13 → Fin 92945 :=
  ![23, 37, 75, 142, 150, 155, 3829, 7239, 8161, 43094, 43417, 54588, 73489]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row32615Datum : Fin 13 → Datum :=
  ![Elkies28.K28R000.datum008, Elkies28.K28R000.datum022, Elkies28.K28R000.datum060,
    Elkies28.K28R000.datum127, Elkies28.K28R000.datum135, Elkies28.K28R000.datum140,
    Elkies28.K28R019.datum014, Elkies28.K28R036.datum022, Elkies28.K28R040.datum144,
    Elkies28.K28Q064.datum077, Elkies28.K28Q065.datum000, Elkies28.K28Z007.datum171,
    Elkies28.K28Z026.datum072]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row32615RationalPrime : Fin 13 → ℕ :=
  ![59, 131, 347, 743, 773, 797, 36587, 73471, 83357, 522191, 526381, 676219, 931757]

/-- Exact absolute ideal norm; the algebraic norm below retains sign -1. -/
private def row32615NormNat : ℕ :=
  2^21 * 3^1 * 5^6 * 7^4 * 11^2 * 13^4 * 17^4 *
    19^2 * 59^1 * 131^1 * 347^1 * 743^1 * 773^1 * 797^1 *
    36587^1 * 73471^1 * 83357^1 * 522191^1 * 526381^1 * 676219^1 * 931757^1

private def row32615Integral : 𝓞 K28Cubic.K :=
  (((row32615A * K28Cubic.c1 - row32615B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row32615B : 𝓞 K28Cubic.K) * theta

private theorem row32615Integral_eq_scaled :
    row32615Integral = Elkies28.K28RowSixteen.scaledRaw row32615A row32615B := rfl

private theorem row32615norm_algebraic :
    Algebra.norm ℤ row32615Integral = -(row32615NormNat : ℤ) := by
  rw [row32615Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row32615A, row32615B, row32615NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row32615norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row32615A row32615B) = -(row32615NormNat : ℤ) := by
  rw [← row32615Integral_eq_scaled]
  exact row32615norm_algebraic

private theorem row32615absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row32615A row32615B}).absNorm =
      row32615NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row32615Integral_eq_scaled, row32615norm_algebraic]
  simp

private theorem row32615datum_rawColumn (j : Fin 13) :
    (row32615Datum j).rawColumn = (row32615RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row32615datum_hcol (j : Fin 13) : (row32615Datum j).rawColumn < 92945 := by
  rw [row32615datum_rawColumn]
  exact (row32615RawCoord j).isLt

private def row32615cert (j : Fin 13) : RootCert :=
  certOfDatum (row32615Datum j) (row32615datum_hcol j)

private theorem row32615cert_original (j : Fin 13) :
    (row32615cert j).original = row32615RawCoord j := by
  apply Fin.ext
  exact row32615datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row32615rawData_at (j : Fin 13) :
    rawData.get (Fin.cast rawData_length.symm (row32615RawCoord j)) =
      K28Column.ofDatum (row32615Datum j) := by
  fin_cases j <;> rfl

private theorem row32615rawPrime_eq (j : Fin 13) :
    rawPrime (row32615RawCoord j) = (row32615Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row32615RawCoord j))).prime = _
  rw [row32615rawData_at]
  rfl

private theorem row32615hprime (j : Fin 13) :
    rawPrime (row32615cert j).original = primeOfCert (row32615cert j) := by
  rw [row32615cert_original, row32615rawPrime_eq]
  exact (primeOfCert_certOfDatum (row32615Datum j) (row32615datum_hcol j)).symm

private theorem row32615datum_prime (j : Fin 13) :
    (row32615Datum j).rationalPrime = row32615RationalPrime j := by
  fin_cases j <;> rfl

private theorem row32615cert_p (j : Fin 13) :
    (row32615cert j).p = row32615RationalPrime j := row32615datum_prime j

private theorem row32615hb (j : Fin 13) : ¬((row32615cert j).p : ℤ) ∣ row32615B := by
  rw [row32615cert_p]
  fin_cases j <;> norm_num [row32615B, row32615RationalPrime]

private theorem row32615hr (j : Fin 13) :
    (row32615A : ZMod (row32615cert j).p) + (row32615B : ZMod (row32615cert j).p) * (row32615cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row32615cert, row32615Datum, certOfDatum, row32615A, row32615B] <;> decide +kernel

private theorem row32615datum_norm_dvd (j : Fin 13) : (row32615Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row32615A row32615B)).natAbs := by
  rw [row32615norm_scaled, row32615datum_prime j]
  fin_cases j <;> norm_num [row32615NormNat, row32615RationalPrime]

private theorem row32615datum_hb (j : Fin 13) :
    ¬((row32615Datum j).rationalPrime : ℤ) ∣ row32615B := row32615hb j

private theorem row32615datum_hr (j : Fin 13) :
    (row32615A : ZMod (row32615Datum j).rationalPrime) +
      (row32615B : ZMod (row32615Datum j).rationalPrime) *
        ((row32615Datum j).rawRoot : ZMod (row32615Datum j).rationalPrime) = 0 := row32615hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row32615datum_mem (j : Fin 13) :
    Elkies28.K28RowSixteen.scaledRaw row32615A row32615B ∈
      (row32615Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row32615A row32615B row32615hab
    (row32615Datum j) (row32615datum_hcol j) (row32615datum_hb j) (row32615datum_hr j) (row32615datum_norm_dvd j)

private def row32615Exponent : Fin 13 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row32615raw_at_cert (j : Fin 13) :
    rawPrincipalExponents row32615A row32615B row32615hab (primeOfCert (row32615cert j)) = row32615Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row32615A row32615B row32615hab (row32615cert j)
    (row32615hb j) (row32615hr j) (row32615Exponent j)
  · rw [row32615cert_p, row32615norm_scaled]
    fin_cases j <;> norm_num [row32615NormNat, row32615RationalPrime, row32615Exponent]
  · rw [row32615cert_p, row32615norm_scaled]
    fin_cases j <;> norm_num [row32615NormNat, row32615RationalPrime, row32615Exponent]

private theorem row32615RawCoord_injective : Function.Injective row32615RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row32615RawCoord] at hv <;> rfl

private theorem row32615hcoord : Function.Injective (fun j => (row32615cert j).original) := by
  intro j l h
  apply row32615RawCoord_injective
  rw [← row32615cert_original j, ← row32615cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row32615RationalPrime_injective : Function.Injective row32615RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row32615RationalPrime] at h <;> rfl

private theorem row32615selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row32615cert j)) := by
  intro j l h
  apply row32615RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row32615cert_p] using ha

private theorem row32615cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row32615NormNat) :
    SmallNine p ∨ ∃ j, p = (row32615cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 59 ∨
      p = 131 ∨
      p = 347 ∨
      p = 743 ∨
      p = 773 ∨
      p = 797 ∨
      p = 36587 ∨
      p = 73471 ∨
      p = 83357 ∨
      p = 522191 ∨
      p = 526381 ∨
      p = 676219 ∨
      p = 931757 := by
    simpa only [
      row32615NormNat,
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
      prime_dvd_pow_eq hp (q := 131) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 347) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 743) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 773) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 797) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 36587) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 73471) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 83357) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 522191) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 526381) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 676219) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 931757) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 59),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 131),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 347),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 743),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 773),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 797),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 36587),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 73471),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 83357),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 522191),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 526381),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 676219),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 931757), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row32615cert_p]; norm_num [row32615RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row32615cert_p]; norm_num [row32615RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row32615cert_p]; norm_num [row32615RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row32615cert_p]; norm_num [row32615RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row32615cert_p]; norm_num [row32615RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row32615cert_p]; norm_num [row32615RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row32615cert_p]; norm_num [row32615RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row32615cert_p]; norm_num [row32615RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row32615cert_p]; norm_num [row32615RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row32615cert_p]; norm_num [row32615RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row32615cert_p]; norm_num [row32615RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row32615cert_p]; norm_num [row32615RationalPrime]⟩
  · exact Or.inr ⟨12, by rw [row32615cert_p]; norm_num [row32615RationalPrime]⟩

private theorem row32615decode :
    decode 131072 32 (FullData.rowCode 32615) = row32615Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row32615parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row32615cert j))) :
    (rawPrincipalExponents row32615A row32615B row32615hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row32615cert j))
        (fun j => lookup row32615Entries (row32615cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row32615raw_at_cert, finiteExponents_apply_of_injective row32615selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row32615Bad : Fin 8 → Fin 92945 :=
  ![1, 3, 6, 8, 9, 10, 12, 13]
private def row32615BadPrime : Fin 8 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19]

private theorem row32615Bad_certified (j : Fin 8) :
    (row32615BadPrime j).Prime ∧ below (rawPrime (row32615Bad j)) = row32615BadPrime j ∧
      SmallNine (row32615BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row32615BadPrime], ?_, by norm_num [row32615BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row32615Entries_bound : ∀ e ∈ row32615Entries, e.1 < 92945 := by
  decide +kernel

private theorem row32615Entries_support : ∀ e ∈ row32615Entries,
    (∃ j, e.1 = (row32615RawCoord j).val) ∨ (∃ j, e.1 = (row32615Bad j).val) := by
  intro e he
  simp only [row32615Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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

private theorem row32615small (c : Fin 92945)
    (hc : lookup row32615Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row32615cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row32615Entries row32615RawCoord row32615Bad row32615BadPrime
    row32615Bad_certified row32615Entries_bound row32615Entries_support c hc
  simpa only [row32615cert_original] using hout

/-- Actual localized matrix relation for source row 32615 at residual slot 30. -/
theorem localizedResidualRow32615 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (32615 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row32615A row32615B row32615hab row32615NormNat row32615absNorm_scaled row32615cert row32615hprime row32615hcoord
    row32615hb row32615hr row32615cover (32615 : Fin 149155) row32615Entries row32615decode row32615parity row32615small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 30. -/
theorem certifiedRow_83448 : certifiedRow (83448 : Fin 92618) = (32615 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 30 = 32615
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83448. -/
theorem localizedResidualRow32615_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83448 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83448]
  exact localizedResidualRow32615 χ

assert_axioms_only localizedResidualRow32615
assert_axioms_only certifiedRow_83448
assert_axioms_only localizedResidualRow32615_at_certifiedIndex

#print sig localizedResidualRow32615
#print sig certifiedRow_83448
#print sig localizedResidualRow32615_at_certifiedIndex
#print axioms localizedResidualRow32615
#print axioms certifiedRow_83448
#print axioms localizedResidualRow32615_at_certifiedIndex

end Source32615

end
end Elkies28.K28ResidualRowBatchThree
