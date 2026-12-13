import K28LocalizedSparseRow
import K28LocalizedFiniteSparseSupport
import K28NonScalarOutsideCertificate
import KrylovData.Tables.ResidualRow
import K28CertifiedRowKernel
import K28Audit.AxiomCheck

/-!
# One certified residual-side localized source-row relation

This is only actual source row 31408, i.e. residual slot 1 at certified position
83419.  It is not a family relation, a generation result, or a global rank claim.
Its 21 nonzero decoded raw entries are partitioned into 10 explicit
SmallNine entries and 11 selected root datums.  Every selected signed coefficient
is identified with the exact raw principal valuation, not merely with its parity.
The algebraic norm is negative; its literal sign is retained below.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28ResidualRow31408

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

/-- Producer values exactly as read at RelationInput.txt line 31409. -/
private def residualA : ℤ := -6980212182347
private def residualB : ℤ := 2

private theorem habResidual : residualA ≠ 0 ∨ residualB ≠ 0 :=
  Or.inr (by decide : residualB ≠ 0)

/-- Exact 21-entry signed-field encoding of actual source row 31408. -/
private def residualRow31408Entries : List Entry :=
  [(1,19), (2,4), (5,6), (6,7), (8,5), (9,3), (10,5), (11,2), (12,5), (13,3), (107,2), (153,2), (211,2), (1158,2), (2677,2), (3067,2), (3346,2), (26316,2), (33738,2), (56844,2), (86406,2)]

/-- Actual raw coordinates of the 11 selected non-small factors. -/
def residualRow31408RawCoord : Fin 11 → Fin 92945 :=
  ![107, 153, 211, 1158, 2677, 3067, 3346, 26316, 33738, 56844, 86406]

/-- Actual retained coordinates from targeted inv/keep lookups. -/
def residualRow31408Retained : Fin 11 → Fin 92638 :=
  ![107, 153, 211, 1158, 2677, 3067, 3346, 26316, 33738, 56822, 86182]

/-- Actual root-labelled raw datums for all 11 selected factors. -/
def residualRow31408Datum : Fin 11 → Datum :=
  ![Elkies28.K28R000.datum092, Elkies28.K28R000.datum138, Elkies28.K28R000.datum196, Elkies28.K28R005.datum143, Elkies28.K28R013.datum062, Elkies28.K28R015.datum052, Elkies28.K28R016.datum131, Elkies28.K28Q022.datum099, Elkies28.K28Q040.datum321, Elkies28.K28Z009.datum427, Elkies28.K28Z038.datum989]

/-- Exact pairwise-distinct selected rational primes. -/
private def residualRow31408RationalPrime : Fin 11 → ℕ :=
  ![547, 797, 1129, 9419, 24077, 28547, 31511, 304021, 399853, 706631, 1110349]

/-- Exact complete absolute ideal norm, with every multiplicity retained. -/
private def residualRow31408NormNat : ℕ :=
  2^21 * 3^2 * 5^9 * 7^4 * 11^2 * 13^4 * 17^5 * 19^2 * 547^1 * 797^1 * 1129^1 * 9419^1 * 24077^1 * 28547^1 * 31511^1 * 304021^1 * 399853^1 * 706631^1 * 1110349^1

private def residualRowIntegral : 𝓞 K28Cubic.K :=
  (((residualA * K28Cubic.c1 - residualB * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (residualB : 𝓞 K28Cubic.K) * theta

private theorem residualRowIntegral_eq_scaled :
    residualRowIntegral = Elkies28.K28RowSixteen.scaledRaw residualA residualB := rfl

private theorem residual_norm_rowIntegral :
    Algebra.norm ℤ residualRowIntegral = -(residualRow31408NormNat : ℤ) := by
  rw [residualRowIntegral, norm_sub_mul_theta]
  norm_num [linearNorm, residualA, residualB, residualRow31408NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem residual_norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw residualA residualB) =
      -(residualRow31408NormNat : ℤ) := by
  rw [← residualRowIntegral_eq_scaled]
  exact residual_norm_rowIntegral

private theorem residual_absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw residualA residualB}).absNorm =
      residualRow31408NormNat := by
  rw [Ideal.absNorm_span_singleton, ← residualRowIntegral_eq_scaled, residual_norm_rowIntegral]
  simp

private theorem datum_rawColumn (i : Fin 11) :
    (residualRow31408Datum i).rawColumn = (residualRow31408RawCoord i).val := by
  fin_cases i <;> rfl

private theorem datum_hcol (i : Fin 11) : (residualRow31408Datum i).rawColumn < 92945 := by
  rw [datum_rawColumn]
  exact (residualRow31408RawCoord i).isLt

private def cert (i : Fin 11) : RootCert := certOfDatum (residualRow31408Datum i) (datum_hcol i)

private theorem datum_prime (i : Fin 11) :
    (residualRow31408Datum i).rationalPrime = residualRow31408RationalPrime i := by
  fin_cases i <;> rfl

private theorem cert_p (i : Fin 11) : (cert i).p = residualRow31408RationalPrime i := datum_prime i

private theorem cert_hb (i : Fin 11) : ¬((cert i).p : ℤ) ∣ residualB := by
  rw [cert_p]
  fin_cases i <;> norm_num [residualB, residualRow31408RationalPrime]

private theorem cert_hr (i : Fin 11) :
    (residualA : ZMod (cert i).p) + (residualB : ZMod (cert i).p) * (cert i).r = 0 := by
  fin_cases i <;>
    norm_num [cert, residualRow31408Datum, certOfDatum, residualA, residualB] <;> decide +kernel

private theorem datum_norm_dvd (i : Fin 11) : (residualRow31408Datum i).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw residualA residualB)).natAbs := by
  rw [residual_norm_scaled, datum_prime i]
  fin_cases i <;> norm_num [residualRow31408NormNat, residualRow31408RationalPrime]

private theorem datum_hb (i : Fin 11) :
    ¬((residualRow31408Datum i).rationalPrime : ℤ) ∣ residualB := cert_hb i

private theorem datum_hr (i : Fin 11) :
    (residualA : ZMod (residualRow31408Datum i).rationalPrime) +
      (residualB : ZMod (residualRow31408Datum i).rationalPrime) *
        ((residualRow31408Datum i).rawRoot : ZMod (residualRow31408Datum i).rationalPrime) = 0 :=
  cert_hr i

/-- Actual root membership for the exact integral scaledRaw element. -/
private theorem datum_mem (i : Fin 11) :
    Elkies28.K28RowSixteen.scaledRaw residualA residualB ∈
      (residualRow31408Datum i).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd residualA residualB habResidual
    (residualRow31408Datum i) (datum_hcol i) (datum_hb i) (datum_hr i) (datum_norm_dvd i)

private def residualExponent : Fin 11 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem raw_at_cert (i : Fin 11) : rawPrincipalExponents residualA residualB habResidual
    (primeOfCert (cert i)) = residualExponent i := by
  apply rawPrincipalExponents_primeOfCert_of_norm residualA residualB habResidual (cert i)
    (cert_hb i) (cert_hr i) (residualExponent i)
  · rw [cert_p, residual_norm_scaled]
    fin_cases i <;> norm_num [residualRow31408NormNat, residualRow31408RationalPrime, residualExponent]
  · rw [cert_p, residual_norm_scaled]
    fin_cases i <;> norm_num [residualRow31408NormNat, residualRow31408RationalPrime, residualExponent]

private theorem raw_at_datum (i : Fin 11) :
    rawPrincipalExponents residualA residualB habResidual
      (residualRow31408Datum i).primeIdeal = residualExponent i := by
  rw [← primeOfCert_certOfDatum (residualRow31408Datum i) (datum_hcol i)]
  exact raw_at_cert i

private theorem rawPrime_eq (i : Fin 11) :
    rawPrime (residualRow31408RawCoord i) = (residualRow31408Datum i).primeIdeal := by
  fin_cases i <;> rfl

private theorem keep_eq (i : Fin 11) :
    FullData.keep (residualRow31408Retained i) = residualRow31408RawCoord i := by
  fin_cases i <;> decide +kernel

/-- Actual retained ordinary primes equal the selected root-datum primes. -/
theorem residualRow31408OrdinaryPrime_eq (i : Fin 11) :
    ordinaryPrime (residualRow31408Retained i) = (residualRow31408Datum i).primeIdeal := by
  rw [ordinaryPrime, keep_eq]
  exact rawPrime_eq i

private theorem rationalPrime_inj {i j : Fin 11}
    (h : (residualRow31408Datum i).primeIdeal = (residualRow31408Datum j).primeIdeal) :
    (residualRow31408Datum i).rationalPrime = (residualRow31408Datum j).rationalPrime := by
  have hu : Ideal.span {((residualRow31408Datum i).rationalPrime : ℤ)} =
      Ideal.span {((residualRow31408Datum j).rationalPrime : ℤ)} := by
    calc
      _ = (residualRow31408Datum i).primeIdeal.asIdeal.under ℤ :=
        (residualRow31408Datum i).primeIdeal_mem.2.over
      _ = (residualRow31408Datum j).primeIdeal.asIdeal.under ℤ := by rw [h]
      _ = _ := (residualRow31408Datum j).primeIdeal_mem.2.over.symm
  have habs := congrArg Ideal.absNorm hu
  simpa only [Ideal.absNorm_span_natCast, Module.finrank_self, pow_one] using habs

/-- Injectivity is finite and proved by distinct underlying rational primes. -/
private theorem ordinary_injective :
    Function.Injective (fun i => ordinaryPrime (residualRow31408Retained i)) := by
  intro i j h
  have hp : (residualRow31408Datum i).rationalPrime = (residualRow31408Datum j).rationalPrime := by
    apply rationalPrime_inj
    rw [← residualRow31408OrdinaryPrime_eq i, ← residualRow31408OrdinaryPrime_eq j]
    exact h
  rw [datum_prime i, datum_prime j] at hp
  fin_cases i <;> fin_cases j <;> norm_num [residualRow31408RationalPrime] at hp <;> rfl

private theorem prime_cover (p : ℕ) (hp : p.Prime) (h : p ∣ residualRow31408NormNat) :
    p ∣ K28Cubic.c1.natAbs ∨ p = 3 ∨ ∃ i, p = (residualRow31408Datum i).rationalPrime := by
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
      p = 547 ∨
      p = 797 ∨
      p = 1129 ∨
      p = 9419 ∨
      p = 24077 ∨
      p = 28547 ∨
      p = 31511 ∨
      p = 304021 ∨
      p = 399853 ∨
      p = 706631 ∨
      p = 1110349 := by
    simpa only [
      residualRow31408NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 9) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 5) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 547) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 797) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1129) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 9419) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 24077) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 28547) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 31511) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 304021) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 399853) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 706631) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1110349) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 547),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 797),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1129),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 9419),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 24077),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 28547),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 31511),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 304021),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 399853),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 706631),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1110349), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inr (Or.inr ⟨0, by rw [datum_prime]; norm_num [residualRow31408RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨1, by rw [datum_prime]; norm_num [residualRow31408RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨2, by rw [datum_prime]; norm_num [residualRow31408RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨3, by rw [datum_prime]; norm_num [residualRow31408RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨4, by rw [datum_prime]; norm_num [residualRow31408RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨5, by rw [datum_prime]; norm_num [residualRow31408RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨6, by rw [datum_prime]; norm_num [residualRow31408RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨7, by rw [datum_prime]; norm_num [residualRow31408RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨8, by rw [datum_prime]; norm_num [residualRow31408RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨9, by rw [datum_prime]; norm_num [residualRow31408RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨10, by rw [datum_prime]; norm_num [residualRow31408RationalPrime]⟩)

private theorem smallNine_cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ residualRow31408NormNat) :
    SmallNine p ∨ ∃ i, p = (residualRow31408Datum i).rationalPrime := by
  rcases prime_cover p hp h with hc | rfl | hs
  · exact Or.inl (smallNine_of_c1_dvd hp hc)
  · exact Or.inl (by simp [SmallNine])
  · exact Or.inr hs

/-- Exact source-row CSR equality, including every nonzero signed small entry. -/
private theorem residualRow31408_decode :
    decode 131072 32 (FullData.rowCode 31408) = residualRow31408Entries := by
  decide +kernel

/-- Every selected signed coefficient equals its exact raw principal valuation. -/
private theorem selected_coeff (j : Fin 11) : lookup residualRow31408Entries
    (FullData.keep (residualRow31408Retained j)).val =
      (rawPrincipalExponents residualA residualB habResidual
        (residualRow31408Datum j).primeIdeal : ℤ) := by
  rw [keep_eq, raw_at_datum]
  fin_cases j <;> decide +kernel

private theorem below_raw (c : Fin 92945) :
    below (rawPrime c) = (rawData.get (Fin.cast rawData_length.symm c)).rationalPrime := by
  change ((rawData.get (Fin.cast rawData_length.symm c)).prime.asIdeal.under ℤ).absNorm = _
  rw [← (rawData.get (Fin.cast rawData_length.symm c)).mem_primesOver.2.over,
    Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]

/-- The 10 remaining nonzero entries carry their real small rational primes. -/
private def residualRow31408Bad : Fin 10 → Fin 92945 :=
  ![1, 2, 5, 6, 8, 9, 10, 11, 12, 13]
private def residualRow31408BadPrime : Fin 10 → ℕ :=
  ![2, 3, 5, 5, 7, 11, 13, 17, 17, 19]

private theorem residualRow31408Bad_certified (j : Fin 10) :
    (residualRow31408BadPrime j).Prime ∧
      below (rawPrime (residualRow31408Bad j)) = residualRow31408BadPrime j ∧
      SmallNine (residualRow31408BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [residualRow31408BadPrime], ?_,
      by norm_num [residualRow31408BadPrime, SmallNine]⟩ <;>
    rw [below_raw] <;> rfl

private theorem residualRow31408Entries_bound : ∀ e ∈ residualRow31408Entries, e.1 < 92945 := by
  decide +kernel

/-- Exact finite support partition; selected coordinates use actual keep proofs. -/
private theorem residualRow31408Entries_support : ∀ e ∈ residualRow31408Entries,
    (∃ j, e.1 = (FullData.keep (residualRow31408Retained j)).val) ∨
      (∃ j, e.1 = (residualRow31408Bad j).val) := by
  intro e he
  simp only [residualRow31408Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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
  · refine Or.inl ⟨0, ?_⟩
    rw [keep_eq (0 : Fin 11)]; rfl
  · refine Or.inl ⟨1, ?_⟩
    rw [keep_eq (1 : Fin 11)]; rfl
  · refine Or.inl ⟨2, ?_⟩
    rw [keep_eq (2 : Fin 11)]; rfl
  · refine Or.inl ⟨3, ?_⟩
    rw [keep_eq (3 : Fin 11)]; rfl
  · refine Or.inl ⟨4, ?_⟩
    rw [keep_eq (4 : Fin 11)]; rfl
  · refine Or.inl ⟨5, ?_⟩
    rw [keep_eq (5 : Fin 11)]; rfl
  · refine Or.inl ⟨6, ?_⟩
    rw [keep_eq (6 : Fin 11)]; rfl
  · refine Or.inl ⟨7, ?_⟩
    rw [keep_eq (7 : Fin 11)]; rfl
  · refine Or.inl ⟨8, ?_⟩
    rw [keep_eq (8 : Fin 11)]; rfl
  · refine Or.inl ⟨9, ?_⟩
    rw [keep_eq (9 : Fin 11)]; rfl
  · refine Or.inl ⟨10, ?_⟩
    rw [keep_eq (10 : Fin 11)]; rfl

/-- A genuine localized relation for actual source matrix row 31408. -/
theorem localizedResidualRow31408 (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (31408 : Fin 149155) = 0 := by
  exact Elkies28.K28LocalizedFiniteSparseSupport.Amod_mulVec_characterEvaluation_of_finite_bad_support
    residualA residualB habResidual residualRow31408NormNat residual_absNorm_scaled
    residualRow31408Datum residualRow31408Retained residualRow31408OrdinaryPrime_eq
    ordinary_injective datum_mem cert_hb smallNine_cover
    (31408 : Fin 149155) residualRow31408Entries residualRow31408_decode selected_coeff
    residualRow31408Bad residualRow31408BadPrime residualRow31408Bad_certified
    residualRow31408Entries_bound residualRow31408Entries_support χ

/-- Precise residual branch equality: position 83419 is residual slot 1. -/
theorem certifiedRow_83419 : certifiedRow (83419 : Fin 92618) = (31408 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 1 = 31408
  decide +kernel

/-- The same source-row equation at its certified residual position. -/
theorem localizedResidualRow31408_at_certifiedIndex (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83419 : Fin 92618)) = 0 := by
  rw [certifiedRow_83419]
  exact localizedResidualRow31408 χ

assert_axioms_only residualRow31408OrdinaryPrime_eq
assert_axioms_only localizedResidualRow31408
assert_axioms_only certifiedRow_83419
assert_axioms_only localizedResidualRow31408_at_certifiedIndex

#print sig residualRow31408OrdinaryPrime_eq
#print sig localizedResidualRow31408
#print sig certifiedRow_83419
#print sig localizedResidualRow31408_at_certifiedIndex
#print axioms residualRow31408OrdinaryPrime_eq
#print axioms localizedResidualRow31408
#print axioms certifiedRow_83419
#print axioms localizedResidualRow31408_at_certifiedIndex

end
end Elkies28.K28ResidualRow31408
