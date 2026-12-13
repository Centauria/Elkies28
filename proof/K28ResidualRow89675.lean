import K28LocalizedSparseRow
import K28LocalizedFiniteSparseSupport
import K28NonScalarOutsideCertificate
import KrylovData.Tables.ResidualRow
import K28CertifiedRowKernel
import K28Audit.AxiomCheck

/-!
# One certified residual-side localized source-row relation

This is only actual source row 89675, i.e. residual slot 3 at certified position
83421.  It is not a family relation, a generation result, or a global rank claim.
Its 21 nonzero decoded raw entries are partitioned into 8 explicit
SmallNine entries and 13 selected root datums.  Every selected signed coefficient
is identified with the exact raw principal valuation, not merely with its parity.
The algebraic norm is positive; its literal sign is retained below.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28ResidualRow89675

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

/-- Producer values exactly as read at RelationInput.txt line 89676. -/
private def residualA : ℤ := 4299094192189
private def residualB : ℤ := 5

private theorem habResidual : residualA ≠ 0 ∨ residualB ≠ 0 :=
  Or.inr (by decide : residualB ≠ 0)

/-- Exact 21-entry signed-field encoding of actual source row 89675. -/
private def residualRow89675Entries : List Entry :=
  [(1,21), (2,2), (6,5), (8,5), (9,3), (10,5), (12,5), (13,3), (23,2), (126,2), (222,2), (267,2), (275,2), (682,2), (3634,2), (4539,2), (7744,2), (11560,2), (22408,2), (32192,2), (46029,2)]

/-- Actual raw coordinates of the 13 selected non-small factors. -/
def residualRow89675RawCoord : Fin 13 → Fin 92945 :=
  ![23, 126, 222, 267, 275, 682, 3634, 4539, 7744, 11560, 22408, 32192, 46029]

/-- Actual retained coordinates from targeted inv/keep lookups. -/
def residualRow89675Retained : Fin 13 → Fin 92638 :=
  ![23, 126, 222, 267, 275, 682, 3634, 4539, 7744, 11560, 22408, 32192, 46025]

/-- Actual root-labelled raw datums for all 13 selected factors. -/
def residualRow89675Datum : Fin 13 → Datum :=
  ![Elkies28.K28R000.datum008, Elkies28.K28R000.datum111, Elkies28.K28R001.datum007, Elkies28.K28R001.datum052, Elkies28.K28R001.datum060, Elkies28.K28R003.datum067, Elkies28.K28R018.datum019, Elkies28.K28R022.datum124, Elkies28.K28R038.datum127, Elkies28.K28R057.datum143, Elkies28.K28Q012.datum191, Elkies28.K28Q036.datum375, Elkies28.K28Q071.datum212]

/-- Exact pairwise-distinct selected rational primes. -/
private def residualRow89675RationalPrime : Fin 13 → ℕ :=
  ![59, 641, 1193, 1579, 1621, 5233, 34457, 44519, 78607, 122719, 254729, 379277, 560827]

/-- Exact complete absolute ideal norm, with every multiplicity retained. -/
private def residualRow89675NormNat : ℕ :=
  2^20 * 3^1 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 * 19^2 * 59^1 * 641^1 * 1193^1 * 1579^1 * 1621^1 * 5233^1 * 34457^1 * 44519^1 * 78607^1 * 122719^1 * 254729^1 * 379277^1 * 560827^1

private def residualRowIntegral : 𝓞 K28Cubic.K :=
  (((residualA * K28Cubic.c1 - residualB * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (residualB : 𝓞 K28Cubic.K) * theta

private theorem residualRowIntegral_eq_scaled :
    residualRowIntegral = Elkies28.K28RowSixteen.scaledRaw residualA residualB := rfl

private theorem residual_norm_rowIntegral :
    Algebra.norm ℤ residualRowIntegral = (residualRow89675NormNat : ℤ) := by
  rw [residualRowIntegral, norm_sub_mul_theta]
  norm_num [linearNorm, residualA, residualB, residualRow89675NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem residual_norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw residualA residualB) =
      (residualRow89675NormNat : ℤ) := by
  rw [← residualRowIntegral_eq_scaled]
  exact residual_norm_rowIntegral

private theorem residual_absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw residualA residualB}).absNorm =
      residualRow89675NormNat := by
  rw [Ideal.absNorm_span_singleton, ← residualRowIntegral_eq_scaled, residual_norm_rowIntegral]
  simp

private theorem datum_rawColumn (i : Fin 13) :
    (residualRow89675Datum i).rawColumn = (residualRow89675RawCoord i).val := by
  fin_cases i <;> rfl

private theorem datum_hcol (i : Fin 13) : (residualRow89675Datum i).rawColumn < 92945 := by
  rw [datum_rawColumn]
  exact (residualRow89675RawCoord i).isLt

private def cert (i : Fin 13) : RootCert := certOfDatum (residualRow89675Datum i) (datum_hcol i)

private theorem datum_prime (i : Fin 13) :
    (residualRow89675Datum i).rationalPrime = residualRow89675RationalPrime i := by
  fin_cases i <;> rfl

private theorem cert_p (i : Fin 13) : (cert i).p = residualRow89675RationalPrime i := datum_prime i

private theorem cert_hb (i : Fin 13) : ¬((cert i).p : ℤ) ∣ residualB := by
  rw [cert_p]
  fin_cases i <;> norm_num [residualB, residualRow89675RationalPrime]

private theorem cert_hr (i : Fin 13) :
    (residualA : ZMod (cert i).p) + (residualB : ZMod (cert i).p) * (cert i).r = 0 := by
  fin_cases i <;>
    norm_num [cert, residualRow89675Datum, certOfDatum, residualA, residualB] <;> decide +kernel

private theorem datum_norm_dvd (i : Fin 13) : (residualRow89675Datum i).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw residualA residualB)).natAbs := by
  rw [residual_norm_scaled, datum_prime i]
  fin_cases i <;> norm_num [residualRow89675NormNat, residualRow89675RationalPrime]

private theorem datum_hb (i : Fin 13) :
    ¬((residualRow89675Datum i).rationalPrime : ℤ) ∣ residualB := cert_hb i

private theorem datum_hr (i : Fin 13) :
    (residualA : ZMod (residualRow89675Datum i).rationalPrime) +
      (residualB : ZMod (residualRow89675Datum i).rationalPrime) *
        ((residualRow89675Datum i).rawRoot : ZMod (residualRow89675Datum i).rationalPrime) = 0 :=
  cert_hr i

/-- Actual root membership for the exact integral scaledRaw element. -/
private theorem datum_mem (i : Fin 13) :
    Elkies28.K28RowSixteen.scaledRaw residualA residualB ∈
      (residualRow89675Datum i).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd residualA residualB habResidual
    (residualRow89675Datum i) (datum_hcol i) (datum_hb i) (datum_hr i) (datum_norm_dvd i)

private def residualExponent : Fin 13 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem raw_at_cert (i : Fin 13) : rawPrincipalExponents residualA residualB habResidual
    (primeOfCert (cert i)) = residualExponent i := by
  apply rawPrincipalExponents_primeOfCert_of_norm residualA residualB habResidual (cert i)
    (cert_hb i) (cert_hr i) (residualExponent i)
  · rw [cert_p, residual_norm_scaled]
    fin_cases i <;> norm_num [residualRow89675NormNat, residualRow89675RationalPrime, residualExponent]
  · rw [cert_p, residual_norm_scaled]
    fin_cases i <;> norm_num [residualRow89675NormNat, residualRow89675RationalPrime, residualExponent]

private theorem raw_at_datum (i : Fin 13) :
    rawPrincipalExponents residualA residualB habResidual
      (residualRow89675Datum i).primeIdeal = residualExponent i := by
  rw [← primeOfCert_certOfDatum (residualRow89675Datum i) (datum_hcol i)]
  exact raw_at_cert i

private theorem rawPrime_eq (i : Fin 13) :
    rawPrime (residualRow89675RawCoord i) = (residualRow89675Datum i).primeIdeal := by
  fin_cases i <;> rfl

private theorem keep_eq (i : Fin 13) :
    FullData.keep (residualRow89675Retained i) = residualRow89675RawCoord i := by
  fin_cases i <;> decide +kernel

/-- Actual retained ordinary primes equal the selected root-datum primes. -/
theorem residualRow89675OrdinaryPrime_eq (i : Fin 13) :
    ordinaryPrime (residualRow89675Retained i) = (residualRow89675Datum i).primeIdeal := by
  rw [ordinaryPrime, keep_eq]
  exact rawPrime_eq i

private theorem rationalPrime_inj {i j : Fin 13}
    (h : (residualRow89675Datum i).primeIdeal = (residualRow89675Datum j).primeIdeal) :
    (residualRow89675Datum i).rationalPrime = (residualRow89675Datum j).rationalPrime := by
  have hu : Ideal.span {((residualRow89675Datum i).rationalPrime : ℤ)} =
      Ideal.span {((residualRow89675Datum j).rationalPrime : ℤ)} := by
    calc
      _ = (residualRow89675Datum i).primeIdeal.asIdeal.under ℤ :=
        (residualRow89675Datum i).primeIdeal_mem.2.over
      _ = (residualRow89675Datum j).primeIdeal.asIdeal.under ℤ := by rw [h]
      _ = _ := (residualRow89675Datum j).primeIdeal_mem.2.over.symm
  have habs := congrArg Ideal.absNorm hu
  simpa only [Ideal.absNorm_span_natCast, Module.finrank_self, pow_one] using habs

/-- Injectivity is finite and proved by distinct underlying rational primes. -/
private theorem ordinary_injective :
    Function.Injective (fun i => ordinaryPrime (residualRow89675Retained i)) := by
  intro i j h
  have hp : (residualRow89675Datum i).rationalPrime = (residualRow89675Datum j).rationalPrime := by
    apply rationalPrime_inj
    rw [← residualRow89675OrdinaryPrime_eq i, ← residualRow89675OrdinaryPrime_eq j]
    exact h
  rw [datum_prime i, datum_prime j] at hp
  fin_cases i <;> fin_cases j <;> norm_num [residualRow89675RationalPrime] at hp <;> rfl

private theorem prime_cover (p : ℕ) (hp : p.Prime) (h : p ∣ residualRow89675NormNat) :
    p ∣ K28Cubic.c1.natAbs ∨ p = 3 ∨ ∃ i, p = (residualRow89675Datum i).rationalPrime := by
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
      p = 59 ∨
      p = 641 ∨
      p = 1193 ∨
      p = 1579 ∨
      p = 1621 ∨
      p = 5233 ∨
      p = 34457 ∨
      p = 44519 ∨
      p = 78607 ∨
      p = 122719 ∨
      p = 254729 ∨
      p = 379277 ∨
      p = 560827 := by
    simpa only [
      residualRow89675NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 20) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 7) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 59) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 641) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1193) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1579) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1621) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5233) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 34457) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 44519) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 78607) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 122719) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 254729) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 379277) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 560827) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 59),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 641),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1193),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1579),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1621),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5233),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 34457),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 44519),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 78607),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 122719),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 254729),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 379277),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 560827), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inr (Or.inr ⟨0, by rw [datum_prime]; norm_num [residualRow89675RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨1, by rw [datum_prime]; norm_num [residualRow89675RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨2, by rw [datum_prime]; norm_num [residualRow89675RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨3, by rw [datum_prime]; norm_num [residualRow89675RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨4, by rw [datum_prime]; norm_num [residualRow89675RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨5, by rw [datum_prime]; norm_num [residualRow89675RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨6, by rw [datum_prime]; norm_num [residualRow89675RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨7, by rw [datum_prime]; norm_num [residualRow89675RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨8, by rw [datum_prime]; norm_num [residualRow89675RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨9, by rw [datum_prime]; norm_num [residualRow89675RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨10, by rw [datum_prime]; norm_num [residualRow89675RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨11, by rw [datum_prime]; norm_num [residualRow89675RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨12, by rw [datum_prime]; norm_num [residualRow89675RationalPrime]⟩)

private theorem smallNine_cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ residualRow89675NormNat) :
    SmallNine p ∨ ∃ i, p = (residualRow89675Datum i).rationalPrime := by
  rcases prime_cover p hp h with hc | rfl | hs
  · exact Or.inl (smallNine_of_c1_dvd hp hc)
  · exact Or.inl (by simp [SmallNine])
  · exact Or.inr hs

/-- Exact source-row CSR equality, including every nonzero signed small entry. -/
private theorem residualRow89675_decode :
    decode 131072 32 (FullData.rowCode 89675) = residualRow89675Entries := by
  decide +kernel

/-- Every selected signed coefficient equals its exact raw principal valuation. -/
private theorem selected_coeff (j : Fin 13) : lookup residualRow89675Entries
    (FullData.keep (residualRow89675Retained j)).val =
      (rawPrincipalExponents residualA residualB habResidual
        (residualRow89675Datum j).primeIdeal : ℤ) := by
  rw [keep_eq, raw_at_datum]
  fin_cases j <;> decide +kernel

private theorem below_raw (c : Fin 92945) :
    below (rawPrime c) = (rawData.get (Fin.cast rawData_length.symm c)).rationalPrime := by
  change ((rawData.get (Fin.cast rawData_length.symm c)).prime.asIdeal.under ℤ).absNorm = _
  rw [← (rawData.get (Fin.cast rawData_length.symm c)).mem_primesOver.2.over,
    Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]

/-- The 8 remaining nonzero entries carry their real small rational primes. -/
private def residualRow89675Bad : Fin 8 → Fin 92945 :=
  ![1, 2, 6, 8, 9, 10, 12, 13]
private def residualRow89675BadPrime : Fin 8 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19]

private theorem residualRow89675Bad_certified (j : Fin 8) :
    (residualRow89675BadPrime j).Prime ∧
      below (rawPrime (residualRow89675Bad j)) = residualRow89675BadPrime j ∧
      SmallNine (residualRow89675BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [residualRow89675BadPrime], ?_,
      by norm_num [residualRow89675BadPrime, SmallNine]⟩ <;>
    rw [below_raw] <;> rfl

private theorem residualRow89675Entries_bound : ∀ e ∈ residualRow89675Entries, e.1 < 92945 := by
  decide +kernel

/-- Exact finite support partition; selected coordinates use actual keep proofs. -/
private theorem residualRow89675Entries_support : ∀ e ∈ residualRow89675Entries,
    (∃ j, e.1 = (FullData.keep (residualRow89675Retained j)).val) ∨
      (∃ j, e.1 = (residualRow89675Bad j).val) := by
  intro e he
  simp only [residualRow89675Entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inr ⟨3, rfl⟩
  · exact Or.inr ⟨4, rfl⟩
  · exact Or.inr ⟨5, rfl⟩
  · exact Or.inr ⟨6, rfl⟩
  · exact Or.inr ⟨7, rfl⟩
  · refine Or.inl ⟨0, ?_⟩
    rw [keep_eq (0 : Fin 13)]; rfl
  · refine Or.inl ⟨1, ?_⟩
    rw [keep_eq (1 : Fin 13)]; rfl
  · refine Or.inl ⟨2, ?_⟩
    rw [keep_eq (2 : Fin 13)]; rfl
  · refine Or.inl ⟨3, ?_⟩
    rw [keep_eq (3 : Fin 13)]; rfl
  · refine Or.inl ⟨4, ?_⟩
    rw [keep_eq (4 : Fin 13)]; rfl
  · refine Or.inl ⟨5, ?_⟩
    rw [keep_eq (5 : Fin 13)]; rfl
  · refine Or.inl ⟨6, ?_⟩
    rw [keep_eq (6 : Fin 13)]; rfl
  · refine Or.inl ⟨7, ?_⟩
    rw [keep_eq (7 : Fin 13)]; rfl
  · refine Or.inl ⟨8, ?_⟩
    rw [keep_eq (8 : Fin 13)]; rfl
  · refine Or.inl ⟨9, ?_⟩
    rw [keep_eq (9 : Fin 13)]; rfl
  · refine Or.inl ⟨10, ?_⟩
    rw [keep_eq (10 : Fin 13)]; rfl
  · refine Or.inl ⟨11, ?_⟩
    rw [keep_eq (11 : Fin 13)]; rfl
  · refine Or.inl ⟨12, ?_⟩
    rw [keep_eq (12 : Fin 13)]; rfl

/-- A genuine localized relation for actual source matrix row 89675. -/
theorem localizedResidualRow89675 (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (89675 : Fin 149155) = 0 := by
  exact Elkies28.K28LocalizedFiniteSparseSupport.Amod_mulVec_characterEvaluation_of_finite_bad_support
    residualA residualB habResidual residualRow89675NormNat residual_absNorm_scaled
    residualRow89675Datum residualRow89675Retained residualRow89675OrdinaryPrime_eq
    ordinary_injective datum_mem cert_hb smallNine_cover
    (89675 : Fin 149155) residualRow89675Entries residualRow89675_decode selected_coeff
    residualRow89675Bad residualRow89675BadPrime residualRow89675Bad_certified
    residualRow89675Entries_bound residualRow89675Entries_support χ

/-- Precise residual branch equality: position 83421 is residual slot 3. -/
theorem certifiedRow_83421 : certifiedRow (83421 : Fin 92618) = (89675 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 3 = 89675
  decide +kernel

/-- The same source-row equation at its certified residual position. -/
theorem localizedResidualRow89675_at_certifiedIndex (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83421 : Fin 92618)) = 0 := by
  rw [certifiedRow_83421]
  exact localizedResidualRow89675 χ

assert_axioms_only residualRow89675OrdinaryPrime_eq
assert_axioms_only localizedResidualRow89675
assert_axioms_only certifiedRow_83421
assert_axioms_only localizedResidualRow89675_at_certifiedIndex

#print sig residualRow89675OrdinaryPrime_eq
#print sig localizedResidualRow89675
#print sig certifiedRow_83421
#print sig localizedResidualRow89675_at_certifiedIndex
#print axioms residualRow89675OrdinaryPrime_eq
#print axioms localizedResidualRow89675
#print axioms certifiedRow_83421
#print axioms localizedResidualRow89675_at_certifiedIndex

end
end Elkies28.K28ResidualRow89675
