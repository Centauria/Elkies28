import K28LocalizedSparseRow
import K28LocalizedFiniteSparseSupport
import K28NonScalarOutsideCertificate
import KrylovData.Tables.ResidualRow
import K28CertifiedRowKernel
import K28Audit.AxiomCheck

/-!
# One certified residual-side localized source-row relation

This is only actual source row 34672, i.e. residual slot zero at certified position
83418.  It is not a family relation, a generation result, or a global rank claim.
Its 20 nonzero decoded raw entries are partitioned into 8 explicit
SmallNine entries and 12 selected root datums.  The selected exponent vector is
not identically one: raw coordinate 65 carries exact coefficient/valuation two.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28LocalizedResidualRow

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

/-- Producer values exactly as read at RelationInput.txt line 34673. -/
private def residualA : ℤ := -6220069540463
private def residualB : ℤ := 4
private theorem habResidual : residualA ≠ 0 ∨ residualB ≠ 0 :=
  Or.inr (by decide : residualB ≠ 0)

/-- Exact twenty-entry signed-field encoding of actual source row 34672. -/
private def residualZeroEntries : List Entry :=
  [(1,17), (3,2), (6,7), (8,5), (9,3), (10,5), (12,5), (13,3), (65,4), (67,2), (158,2), (371,2),
    (674,2), (3264,2), (9435,2), (10486,2), (10795,2), (21242,2), (24051,2), (34150,2)]

/-- Actual raw coordinates of the twelve selected non-small factors. -/
def residualZeroRawCoord : Fin 12 → Fin 92945 :=
  ![65, 67, 158, 371, 674, 3264, 9435, 10486, 10795, 21242, 24051, 34150]

/-- Actual retained coordinates from targeted inv/keep lookups. -/
def residualZeroRetained : Fin 12 → Fin 92638 :=
  ![65, 67, 158, 371, 674, 3264, 9435, 10486, 10795, 21242, 24051, 34150]

/-- Actual root-labelled raw datums for all twelve selected factors. -/
def residualZeroDatum : Fin 12 → Datum :=
  ![Elkies28.K28R000.datum050, Elkies28.K28R000.datum052, Elkies28.K28R000.datum143,
    Elkies28.K28R001.datum156, Elkies28.K28R003.datum059, Elkies28.K28R016.datum049,
    Elkies28.K28R047.datum018, Elkies28.K28R052.datum069, Elkies28.K28R053.datum178,
    Elkies28.K28Q009.datum225, Elkies28.K28Q016.datum234, Elkies28.K28Q041.datum333]

/-- Exact pairwise-distinct selected rational primes. -/
private def residualZeroRationalPrime : Fin 12 → ℕ :=
  ![281, 307, 821, 2551, 5147, 30431, 98369, 110749, 114571, 240047, 275183, 405701]

/-- Exact complete absolute ideal norm, with every multiplicity retained. -/
private def residualZeroNormNat : ℕ :=
  2^22 * 3^1 * 5^6 * 7^4 * 11^2 * 13^4 * 17^4 * 19^2 * 281^2 * 307^1 * 821^1 * 2551^1 * 5147^1 * 30431^1 * 98369^1 * 110749^1 * 114571^1 * 240047^1 * 275183^1 * 405701^1

private def residualRowIntegral : 𝓞 K28Cubic.K :=
  (((residualA * K28Cubic.c1 - residualB * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (residualB : 𝓞 K28Cubic.K) * theta

private theorem residualRowIntegral_eq_scaled :
    residualRowIntegral = Elkies28.K28RowSixteen.scaledRaw residualA residualB := rfl

private theorem residual_norm_rowIntegral :
    Algebra.norm ℤ residualRowIntegral = (residualZeroNormNat : ℤ) := by
  rw [residualRowIntegral, norm_sub_mul_theta]
  norm_num [linearNorm, residualA, residualB, residualZeroNormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem residual_norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw residualA residualB) =
      (residualZeroNormNat : ℤ) := by
  rw [← residualRowIntegral_eq_scaled]
  exact residual_norm_rowIntegral

private theorem residual_absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw residualA residualB}).absNorm =
      residualZeroNormNat := by
  rw [Ideal.absNorm_span_singleton, ← residualRowIntegral_eq_scaled, residual_norm_rowIntegral]
  simp

private theorem datum_rawColumn (i : Fin 12) :
    (residualZeroDatum i).rawColumn = (residualZeroRawCoord i).val := by
  fin_cases i <;> rfl

private theorem datum_hcol (i : Fin 12) : (residualZeroDatum i).rawColumn < 92945 := by
  rw [datum_rawColumn]
  exact (residualZeroRawCoord i).isLt

private def cert (i : Fin 12) : RootCert := certOfDatum (residualZeroDatum i) (datum_hcol i)

private theorem datum_prime (i : Fin 12) :
    (residualZeroDatum i).rationalPrime = residualZeroRationalPrime i := by
  fin_cases i <;> rfl

private theorem cert_p (i : Fin 12) : (cert i).p = residualZeroRationalPrime i := datum_prime i

private theorem cert_hb (i : Fin 12) : ¬((cert i).p : ℤ) ∣ residualB := by
  rw [cert_p]
  fin_cases i <;> norm_num [residualB, residualZeroRationalPrime]

private theorem cert_hr (i : Fin 12) :
    (residualA : ZMod (cert i).p) + (residualB : ZMod (cert i).p) * (cert i).r = 0 := by
  fin_cases i <;>
    norm_num [cert, residualZeroDatum, certOfDatum, residualA, residualB] <;> decide +kernel

private theorem datum_norm_dvd (i : Fin 12) : (residualZeroDatum i).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw residualA residualB)).natAbs := by
  rw [residual_norm_scaled, datum_prime i]
  fin_cases i <;> norm_num [residualZeroNormNat, residualZeroRationalPrime]

private theorem datum_hb (i : Fin 12) :
    ¬((residualZeroDatum i).rationalPrime : ℤ) ∣ residualB := cert_hb i

private theorem datum_hr (i : Fin 12) :
    (residualA : ZMod (residualZeroDatum i).rationalPrime) +
      (residualB : ZMod (residualZeroDatum i).rationalPrime) *
        ((residualZeroDatum i).rawRoot : ZMod (residualZeroDatum i).rationalPrime) = 0 :=
  cert_hr i

/-- Actual root membership for the exact integral scaledRaw element. -/
private theorem datum_mem (i : Fin 12) :
    Elkies28.K28RowSixteen.scaledRaw residualA residualB ∈
      (residualZeroDatum i).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd residualA residualB habResidual
    (residualZeroDatum i) (datum_hcol i) (datum_hb i) (datum_hr i) (datum_norm_dvd i)

private def residualExponent : Fin 12 → ℕ :=
  ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem raw_at_cert (i : Fin 12) : rawPrincipalExponents residualA residualB habResidual
    (primeOfCert (cert i)) = residualExponent i := by
  apply rawPrincipalExponents_primeOfCert_of_norm residualA residualB habResidual (cert i)
    (cert_hb i) (cert_hr i) (residualExponent i)
  · rw [cert_p, residual_norm_scaled]
    fin_cases i <;> norm_num [residualZeroNormNat, residualZeroRationalPrime, residualExponent]
  · rw [cert_p, residual_norm_scaled]
    fin_cases i <;> norm_num [residualZeroNormNat, residualZeroRationalPrime, residualExponent]

private theorem raw_at_datum (i : Fin 12) :
    rawPrincipalExponents residualA residualB habResidual
      (residualZeroDatum i).primeIdeal = residualExponent i := by
  rw [← primeOfCert_certOfDatum (residualZeroDatum i) (datum_hcol i)]
  exact raw_at_cert i

private theorem rawPrime_eq (i : Fin 12) :
    rawPrime (residualZeroRawCoord i) = (residualZeroDatum i).primeIdeal := by
  fin_cases i <;> rfl

private theorem keep_eq (i : Fin 12) :
    FullData.keep (residualZeroRetained i) = residualZeroRawCoord i := by
  fin_cases i <;> decide +kernel

/-- Actual retained ordinary primes equal the selected root-datum primes. -/
theorem residualZeroOrdinaryPrime_eq (i : Fin 12) :
    ordinaryPrime (residualZeroRetained i) = (residualZeroDatum i).primeIdeal := by
  rw [ordinaryPrime, keep_eq]
  exact rawPrime_eq i

private theorem rationalPrime_inj {i j : Fin 12}
    (h : (residualZeroDatum i).primeIdeal = (residualZeroDatum j).primeIdeal) :
    (residualZeroDatum i).rationalPrime = (residualZeroDatum j).rationalPrime := by
  have hu : Ideal.span {((residualZeroDatum i).rationalPrime : ℤ)} =
      Ideal.span {((residualZeroDatum j).rationalPrime : ℤ)} := by
    calc
      _ = (residualZeroDatum i).primeIdeal.asIdeal.under ℤ :=
        (residualZeroDatum i).primeIdeal_mem.2.over
      _ = (residualZeroDatum j).primeIdeal.asIdeal.under ℤ := by rw [h]
      _ = _ := (residualZeroDatum j).primeIdeal_mem.2.over.symm
  have habs := congrArg Ideal.absNorm hu
  simpa only [Ideal.absNorm_span_natCast, Module.finrank_self, pow_one] using habs

/-- Injectivity is finite and proved by distinct underlying rational primes. -/
private theorem ordinary_injective :
    Function.Injective (fun i => ordinaryPrime (residualZeroRetained i)) := by
  intro i j h
  have hp : (residualZeroDatum i).rationalPrime = (residualZeroDatum j).rationalPrime := by
    apply rationalPrime_inj
    rw [← residualZeroOrdinaryPrime_eq i, ← residualZeroOrdinaryPrime_eq j]
    exact h
  rw [datum_prime i, datum_prime j] at hp
  fin_cases i <;> fin_cases j <;> norm_num [residualZeroRationalPrime] at hp <;> rfl

private theorem prime_cover (p : ℕ) (hp : p.Prime) (h : p ∣ residualZeroNormNat) :
    p ∣ K28Cubic.c1.natAbs ∨ p = 3 ∨ ∃ i, p = (residualZeroDatum i).rationalPrime := by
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
      p = 281 ∨
      p = 307 ∨
      p = 821 ∨
      p = 2551 ∨
      p = 5147 ∨
      p = 30431 ∨
      p = 98369 ∨
      p = 110749 ∨
      p = 114571 ∨
      p = 240047 ∨
      p = 275183 ∨
      p = 405701 := by
    simpa only [
      residualZeroNormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 22) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 6) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 281) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 307) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 821) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 2551) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5147) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 30431) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 98369) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 110749) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 114571) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 240047) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 275183) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 405701) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 281),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 307),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 821),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2551),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5147),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 30431),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 98369),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 110749),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 114571),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 240047),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 275183),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 405701), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inr (Or.inr ⟨0, by rw [datum_prime]; norm_num [residualZeroRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨1, by rw [datum_prime]; norm_num [residualZeroRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨2, by rw [datum_prime]; norm_num [residualZeroRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨3, by rw [datum_prime]; norm_num [residualZeroRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨4, by rw [datum_prime]; norm_num [residualZeroRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨5, by rw [datum_prime]; norm_num [residualZeroRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨6, by rw [datum_prime]; norm_num [residualZeroRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨7, by rw [datum_prime]; norm_num [residualZeroRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨8, by rw [datum_prime]; norm_num [residualZeroRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨9, by rw [datum_prime]; norm_num [residualZeroRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨10, by rw [datum_prime]; norm_num [residualZeroRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨11, by rw [datum_prime]; norm_num [residualZeroRationalPrime]⟩)

private theorem smallNine_cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ residualZeroNormNat) :
    SmallNine p ∨ ∃ i, p = (residualZeroDatum i).rationalPrime := by
  rcases prime_cover p hp h with hc | rfl | hs
  · exact Or.inl (smallNine_of_c1_dvd hp hc)
  · exact Or.inl (by simp [SmallNine])
  · exact Or.inr hs

/-- Exact source-row CSR equality, including every nonzero signed small entry. -/
private theorem residualZero_decode :
    decode 131072 32 (FullData.rowCode 34672) = residualZeroEntries := by
  decide +kernel

/-- Every selected signed coefficient equals its exact raw principal valuation. -/
private theorem selected_coeff (j : Fin 12) : lookup residualZeroEntries
    (FullData.keep (residualZeroRetained j)).val =
      (rawPrincipalExponents residualA residualB habResidual
        (residualZeroDatum j).primeIdeal : ℤ) := by
  rw [keep_eq, raw_at_datum]
  fin_cases j <;> decide +kernel

private theorem below_raw (c : Fin 92945) :
    below (rawPrime c) = (rawData.get (Fin.cast rawData_length.symm c)).rationalPrime := by
  change ((rawData.get (Fin.cast rawData_length.symm c)).prime.asIdeal.under ℤ).absNorm = _
  rw [← (rawData.get (Fin.cast rawData_length.symm c)).mem_primesOver.2.over,
    Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]

/-- The eight remaining nonzero entries carry their real small rational primes. -/
private def residualZeroBad : Fin 8 → Fin 92945 :=
  ![1, 3, 6, 8, 9, 10, 12, 13]
private def residualZeroBadPrime : Fin 8 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19]

private theorem residualZeroBad_certified (j : Fin 8) :
    (residualZeroBadPrime j).Prime ∧
      below (rawPrime (residualZeroBad j)) = residualZeroBadPrime j ∧
      SmallNine (residualZeroBadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [residualZeroBadPrime], ?_,
      by norm_num [residualZeroBadPrime, SmallNine]⟩ <;>
    rw [below_raw] <;> rfl

private theorem residualZeroEntries_bound : ∀ e ∈ residualZeroEntries, e.1 < 92945 := by
  decide +kernel

/-- Exact finite support partition; selected coordinates use actual keep proofs. -/
private theorem residualZeroEntries_support : ∀ e ∈ residualZeroEntries,
    (∃ j, e.1 = (FullData.keep (residualZeroRetained j)).val) ∨
      (∃ j, e.1 = (residualZeroBad j).val) := by
  intro e he
  simp only [residualZeroEntries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inr ⟨3, rfl⟩
  · exact Or.inr ⟨4, rfl⟩
  · exact Or.inr ⟨5, rfl⟩
  · exact Or.inr ⟨6, rfl⟩
  · exact Or.inr ⟨7, rfl⟩
  · refine Or.inl ⟨0, ?_⟩
    rw [keep_eq (0 : Fin 12)]; rfl
  · refine Or.inl ⟨1, ?_⟩
    rw [keep_eq (1 : Fin 12)]; rfl
  · refine Or.inl ⟨2, ?_⟩
    rw [keep_eq (2 : Fin 12)]; rfl
  · refine Or.inl ⟨3, ?_⟩
    rw [keep_eq (3 : Fin 12)]; rfl
  · refine Or.inl ⟨4, ?_⟩
    rw [keep_eq (4 : Fin 12)]; rfl
  · refine Or.inl ⟨5, ?_⟩
    rw [keep_eq (5 : Fin 12)]; rfl
  · refine Or.inl ⟨6, ?_⟩
    rw [keep_eq (6 : Fin 12)]; rfl
  · refine Or.inl ⟨7, ?_⟩
    rw [keep_eq (7 : Fin 12)]; rfl
  · refine Or.inl ⟨8, ?_⟩
    rw [keep_eq (8 : Fin 12)]; rfl
  · refine Or.inl ⟨9, ?_⟩
    rw [keep_eq (9 : Fin 12)]; rfl
  · refine Or.inl ⟨10, ?_⟩
    rw [keep_eq (10 : Fin 12)]; rfl
  · refine Or.inl ⟨11, ?_⟩
    rw [keep_eq (11 : Fin 12)]; rfl

/-- A genuine localized relation for actual source matrix row 34672. -/
theorem localizedResidualRowZero (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (34672 : Fin 149155) = 0 := by
  exact Elkies28.K28LocalizedFiniteSparseSupport.Amod_mulVec_characterEvaluation_of_finite_bad_support
    residualA residualB habResidual residualZeroNormNat residual_absNorm_scaled
    residualZeroDatum residualZeroRetained residualZeroOrdinaryPrime_eq
    ordinary_injective datum_mem cert_hb smallNine_cover
    (34672 : Fin 149155) residualZeroEntries residualZero_decode selected_coeff
    residualZeroBad residualZeroBadPrime residualZeroBad_certified
    residualZeroEntries_bound residualZeroEntries_support χ

/-- Precise residual branch equality: certified position 83418 is residual slot zero. -/
theorem certifiedRow_83418 : certifiedRow (83418 : Fin 92618) = (34672 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 0 = 34672
  decide +kernel

/-- The same source-row equation at its certified residual position. -/
theorem localizedResidualRowZero_at_certifiedIndex (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83418 : Fin 92618)) = 0 := by
  rw [certifiedRow_83418]
  exact localizedResidualRowZero χ

assert_axioms_only residualZeroOrdinaryPrime_eq
assert_axioms_only localizedResidualRowZero
assert_axioms_only certifiedRow_83418
assert_axioms_only localizedResidualRowZero_at_certifiedIndex

#print residualZeroOrdinaryPrime_eq
#print localizedResidualRowZero
#print certifiedRow_83418
#print localizedResidualRowZero_at_certifiedIndex
#print axioms residualZeroOrdinaryPrime_eq
#print axioms localizedResidualRowZero
#print axioms certifiedRow_83418
#print axioms localizedResidualRowZero_at_certifiedIndex

end
end Elkies28.K28LocalizedResidualRow
