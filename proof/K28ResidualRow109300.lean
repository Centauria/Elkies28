import K28LocalizedSparseRow
import K28LocalizedFiniteSparseSupport
import K28NonScalarOutsideCertificate
import KrylovData.Tables.ResidualRow
import K28CertifiedRowKernel
import K28Audit.AxiomCheck

/-!
# One certified residual-side localized source-row relation

This is only actual source row 109300, i.e. residual slot 18 at certified position
83436.  It is not a family relation, a generation result, or a global rank claim.
Its 23 nonzero decoded raw entries are partitioned into 9 explicit
SmallNine entries and 14 selected root datums.  Every selected signed coefficient
is identified with the exact raw principal valuation, not merely with its parity.
The algebraic norm is negative; its literal sign is retained below.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28ResidualRow109300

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

/-- Producer values exactly as read at RelationInput.txt line 109301. -/
private def residualA : ℤ := 8531390670796
private def residualB : ℤ := 3
private theorem habResidual : residualA ≠ 0 ∨ residualB ≠ 0 :=
  Or.inr (by decide : residualB ≠ 0)

/-- Exact 23-entry signed-field encoding of actual source row 109300. -/
private def residualRow109300Entries : List Entry :=
  [(0,2), (1,21), (6,7), (7,2), (8,5), (9,3), (10,5), (12,5), (13,3), (15,2), (29,2), (31,2),
    (105,2), (174,2), (247,2), (606,2), (1232,2), (1755,2), (3259,2), (21202,2), (24711,2),
    (29285,2), (47066,2)]

/-- Actual raw coordinates of the 14 selected non-small factors. -/
def residualRow109300RawCoord : Fin 14 → Fin 92945 :=
  ![15, 29, 31, 105, 174, 247, 606, 1232, 1755, 3259, 21202, 24711, 29285, 47066]

/-- Actual retained coordinates from targeted inv/keep lookups. -/
def residualRow109300Retained : Fin 14 → Fin 92638 :=
  ![15, 29, 31, 105, 174, 247, 606, 1232, 1755, 3259, 21202, 24711, 29285, 47062]

/-- Actual root-labelled raw datums for all 14 selected factors. -/
def residualRow109300Datum : Fin 14 → Datum :=
  ![Elkies28.K28R000.datum000, Elkies28.K28R000.datum014, Elkies28.K28R000.datum016,
    Elkies28.K28R000.datum090, Elkies28.K28R000.datum159, Elkies28.K28R001.datum032,
    Elkies28.K28R002.datum191, Elkies28.K28R006.datum017, Elkies28.K28R008.datum140,
    Elkies28.K28R016.datum044, Elkies28.K28Q009.datum185, Elkies28.K28Q018.datum094,
    Elkies28.K28Q029.datum268, Elkies28.K28Q074.datum049]

/-- Exact pairwise-distinct selected rational primes. -/
private def residualRow109300RationalPrime : Fin 14 → ℕ :=
  ![29, 101, 107, 547, 947, 1433, 4517, 10139, 14951, 30347, 239527, 283501, 341597, 573863]

/-- Exact complete absolute ideal norm, with every multiplicity retained. -/
private def residualRow109300NormNat : ℕ :=
  2^21 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 * 19^2 * 29^1 * 101^1 * 107^1 * 547^1 * 947^1 * 1433^1 * 4517^1 * 10139^1 * 14951^1 * 30347^1 * 239527^1 * 283501^1 * 341597^1 * 573863^1

private def residualRowIntegral : 𝓞 K28Cubic.K :=
  (((residualA * K28Cubic.c1 - residualB * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (residualB : 𝓞 K28Cubic.K) * theta

private theorem residualRowIntegral_eq_scaled :
    residualRowIntegral = Elkies28.K28RowSixteen.scaledRaw residualA residualB := rfl

private theorem residual_norm_rowIntegral :
    Algebra.norm ℤ residualRowIntegral = -(residualRow109300NormNat : ℤ) := by
  rw [residualRowIntegral, norm_sub_mul_theta]
  norm_num [linearNorm, residualA, residualB, residualRow109300NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem residual_norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw residualA residualB) =
      -(residualRow109300NormNat : ℤ) := by
  rw [← residualRowIntegral_eq_scaled]
  exact residual_norm_rowIntegral

private theorem residual_absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw residualA residualB}).absNorm =
      residualRow109300NormNat := by
  rw [Ideal.absNorm_span_singleton, ← residualRowIntegral_eq_scaled, residual_norm_rowIntegral]
  simp

private theorem datum_rawColumn (i : Fin 14) :
    (residualRow109300Datum i).rawColumn = (residualRow109300RawCoord i).val := by
  fin_cases i <;> rfl

private theorem datum_hcol (i : Fin 14) : (residualRow109300Datum i).rawColumn < 92945 := by
  rw [datum_rawColumn]
  exact (residualRow109300RawCoord i).isLt

private def cert (i : Fin 14) : RootCert := certOfDatum (residualRow109300Datum i) (datum_hcol i)

private theorem datum_prime (i : Fin 14) :
    (residualRow109300Datum i).rationalPrime = residualRow109300RationalPrime i := by
  fin_cases i <;> rfl

private theorem cert_p (i : Fin 14) : (cert i).p = residualRow109300RationalPrime i := datum_prime i

private theorem cert_hb (i : Fin 14) : ¬((cert i).p : ℤ) ∣ residualB := by
  rw [cert_p]
  fin_cases i <;> norm_num [residualB, residualRow109300RationalPrime]

private theorem cert_hr (i : Fin 14) :
    (residualA : ZMod (cert i).p) + (residualB : ZMod (cert i).p) * (cert i).r = 0 := by
  fin_cases i <;>
    norm_num [cert, residualRow109300Datum, certOfDatum, residualA, residualB] <;> decide +kernel

private theorem datum_norm_dvd (i : Fin 14) : (residualRow109300Datum i).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw residualA residualB)).natAbs := by
  rw [residual_norm_scaled, datum_prime i]
  fin_cases i <;> norm_num [residualRow109300NormNat, residualRow109300RationalPrime]

private theorem datum_hb (i : Fin 14) :
    ¬((residualRow109300Datum i).rationalPrime : ℤ) ∣ residualB := cert_hb i

private theorem datum_hr (i : Fin 14) :
    (residualA : ZMod (residualRow109300Datum i).rationalPrime) +
      (residualB : ZMod (residualRow109300Datum i).rationalPrime) *
        ((residualRow109300Datum i).rawRoot : ZMod (residualRow109300Datum i).rationalPrime) = 0 :=
  cert_hr i

/-- Actual root membership for the exact integral scaledRaw element. -/
private theorem datum_mem (i : Fin 14) :
    Elkies28.K28RowSixteen.scaledRaw residualA residualB ∈
      (residualRow109300Datum i).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd residualA residualB habResidual
    (residualRow109300Datum i) (datum_hcol i) (datum_hb i) (datum_hr i) (datum_norm_dvd i)

private def residualExponent : Fin 14 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem raw_at_cert (i : Fin 14) : rawPrincipalExponents residualA residualB habResidual
    (primeOfCert (cert i)) = residualExponent i := by
  apply rawPrincipalExponents_primeOfCert_of_norm residualA residualB habResidual (cert i)
    (cert_hb i) (cert_hr i) (residualExponent i)
  · rw [cert_p, residual_norm_scaled]
    fin_cases i <;> norm_num [residualRow109300NormNat, residualRow109300RationalPrime, residualExponent]
  · rw [cert_p, residual_norm_scaled]
    fin_cases i <;> norm_num [residualRow109300NormNat, residualRow109300RationalPrime, residualExponent]

private theorem raw_at_datum (i : Fin 14) :
    rawPrincipalExponents residualA residualB habResidual
      (residualRow109300Datum i).primeIdeal = residualExponent i := by
  rw [← primeOfCert_certOfDatum (residualRow109300Datum i) (datum_hcol i)]
  exact raw_at_cert i

private theorem rawPrime_eq (i : Fin 14) :
    rawPrime (residualRow109300RawCoord i) = (residualRow109300Datum i).primeIdeal := by
  fin_cases i <;> rfl

private theorem keep_eq (i : Fin 14) :
    FullData.keep (residualRow109300Retained i) = residualRow109300RawCoord i := by
  fin_cases i <;> decide +kernel

/-- Actual retained ordinary primes equal the selected root-datum primes. -/
theorem residualRow109300OrdinaryPrime_eq (i : Fin 14) :
    ordinaryPrime (residualRow109300Retained i) = (residualRow109300Datum i).primeIdeal := by
  rw [ordinaryPrime, keep_eq]
  exact rawPrime_eq i

private theorem rationalPrime_inj {i j : Fin 14}
    (h : (residualRow109300Datum i).primeIdeal = (residualRow109300Datum j).primeIdeal) :
    (residualRow109300Datum i).rationalPrime = (residualRow109300Datum j).rationalPrime := by
  have hu : Ideal.span {((residualRow109300Datum i).rationalPrime : ℤ)} =
      Ideal.span {((residualRow109300Datum j).rationalPrime : ℤ)} := by
    calc
      _ = (residualRow109300Datum i).primeIdeal.asIdeal.under ℤ :=
        (residualRow109300Datum i).primeIdeal_mem.2.over
      _ = (residualRow109300Datum j).primeIdeal.asIdeal.under ℤ := by rw [h]
      _ = _ := (residualRow109300Datum j).primeIdeal_mem.2.over.symm
  have habs := congrArg Ideal.absNorm hu
  simpa only [Ideal.absNorm_span_natCast, Module.finrank_self, pow_one] using habs

/-- Injectivity is finite and proved by distinct underlying rational primes. -/
private theorem ordinary_injective :
    Function.Injective (fun i => ordinaryPrime (residualRow109300Retained i)) := by
  intro i j h
  have hp : (residualRow109300Datum i).rationalPrime = (residualRow109300Datum j).rationalPrime := by
    apply rationalPrime_inj
    rw [← residualRow109300OrdinaryPrime_eq i, ← residualRow109300OrdinaryPrime_eq j]
    exact h
  rw [datum_prime i, datum_prime j] at hp
  fin_cases i <;> fin_cases j <;> norm_num [residualRow109300RationalPrime] at hp <;> rfl

private theorem prime_cover (p : ℕ) (hp : p.Prime) (h : p ∣ residualRow109300NormNat) :
    p ∣ K28Cubic.c1.natAbs ∨ p = 3 ∨ ∃ i, p = (residualRow109300Datum i).rationalPrime := by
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
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 29 ∨
      p = 101 ∨
      p = 107 ∨
      p = 547 ∨
      p = 947 ∨
      p = 1433 ∨
      p = 4517 ∨
      p = 10139 ∨
      p = 14951 ∨
      p = 30347 ∨
      p = 239527 ∨
      p = 283501 ∨
      p = 341597 ∨
      p = 573863 := by
    simpa only [
      residualRow109300NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 7) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 29) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 101) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 107) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 547) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 947) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1433) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 4517) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 10139) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 14951) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 30347) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 239527) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 283501) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 341597) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 573863) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 29),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 101),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 107),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 547),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 947),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1433),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 4517),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 10139),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 14951),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 30347),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 239527),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 283501),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 341597),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 573863), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inr (Or.inr ⟨0, by rw [datum_prime]; norm_num [residualRow109300RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨1, by rw [datum_prime]; norm_num [residualRow109300RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨2, by rw [datum_prime]; norm_num [residualRow109300RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨3, by rw [datum_prime]; norm_num [residualRow109300RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨4, by rw [datum_prime]; norm_num [residualRow109300RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨5, by rw [datum_prime]; norm_num [residualRow109300RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨6, by rw [datum_prime]; norm_num [residualRow109300RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨7, by rw [datum_prime]; norm_num [residualRow109300RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨8, by rw [datum_prime]; norm_num [residualRow109300RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨9, by rw [datum_prime]; norm_num [residualRow109300RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨10, by rw [datum_prime]; norm_num [residualRow109300RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨11, by rw [datum_prime]; norm_num [residualRow109300RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨12, by rw [datum_prime]; norm_num [residualRow109300RationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨13, by rw [datum_prime]; norm_num [residualRow109300RationalPrime]⟩)

private theorem smallNine_cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ residualRow109300NormNat) :
    SmallNine p ∨ ∃ i, p = (residualRow109300Datum i).rationalPrime := by
  rcases prime_cover p hp h with hc | rfl | hs
  · exact Or.inl (smallNine_of_c1_dvd hp hc)
  · exact Or.inl (by simp [SmallNine])
  · exact Or.inr hs

/-- Exact source-row CSR equality, including every nonzero signed small entry. -/
private theorem residualRow109300_decode :
    decode 131072 32 (FullData.rowCode 109300) = residualRow109300Entries := by
  decide +kernel

/-- Every selected signed coefficient equals its exact raw principal valuation. -/
private theorem selected_coeff (j : Fin 14) : lookup residualRow109300Entries
    (FullData.keep (residualRow109300Retained j)).val =
      (rawPrincipalExponents residualA residualB habResidual
        (residualRow109300Datum j).primeIdeal : ℤ) := by
  rw [keep_eq, raw_at_datum]
  fin_cases j <;> decide +kernel

private theorem below_raw (c : Fin 92945) :
    below (rawPrime c) = (rawData.get (Fin.cast rawData_length.symm c)).rationalPrime := by
  change ((rawData.get (Fin.cast rawData_length.symm c)).prime.asIdeal.under ℤ).absNorm = _
  rw [← (rawData.get (Fin.cast rawData_length.symm c)).mem_primesOver.2.over,
    Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]

/-- The 9 remaining nonzero entries carry their real small rational primes. -/
private def residualRow109300Bad : Fin 9 → Fin 92945 :=
  ![0, 1, 6, 7, 8, 9, 10, 12, 13]
private def residualRow109300BadPrime : Fin 9 → ℕ :=
  ![2, 2, 5, 5, 7, 11, 13, 17, 19]

private theorem residualRow109300Bad_certified (j : Fin 9) :
    (residualRow109300BadPrime j).Prime ∧
      below (rawPrime (residualRow109300Bad j)) = residualRow109300BadPrime j ∧
      SmallNine (residualRow109300BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [residualRow109300BadPrime], ?_,
      by norm_num [residualRow109300BadPrime, SmallNine]⟩ <;>
    rw [below_raw] <;> rfl

private theorem residualRow109300Entries_bound : ∀ e ∈ residualRow109300Entries, e.1 < 92945 := by
  decide +kernel

/-- Exact finite support partition; selected coordinates use actual keep proofs. -/
private theorem residualRow109300Entries_support : ∀ e ∈ residualRow109300Entries,
    (∃ j, e.1 = (FullData.keep (residualRow109300Retained j)).val) ∨
      (∃ j, e.1 = (residualRow109300Bad j).val) := by
  intro e he
  simp only [residualRow109300Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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

/-- A genuine localized relation for actual source matrix row 109300. -/
theorem localizedResidualRow109300 (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (109300 : Fin 149155) = 0 := by
  exact Elkies28.K28LocalizedFiniteSparseSupport.Amod_mulVec_characterEvaluation_of_finite_bad_support
    residualA residualB habResidual residualRow109300NormNat residual_absNorm_scaled
    residualRow109300Datum residualRow109300Retained residualRow109300OrdinaryPrime_eq
    ordinary_injective datum_mem cert_hb smallNine_cover
    (109300 : Fin 149155) residualRow109300Entries residualRow109300_decode selected_coeff
    residualRow109300Bad residualRow109300BadPrime residualRow109300Bad_certified
    residualRow109300Entries_bound residualRow109300Entries_support χ

/-- Precise residual branch equality: position 83436 is residual slot 18. -/
theorem certifiedRow_83436 : certifiedRow (83436 : Fin 92618) = (109300 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 18 = 109300
  decide +kernel

/-- The same source-row equation at its certified residual position. -/
theorem localizedResidualRow109300_at_certifiedIndex (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83436 : Fin 92618)) = 0 := by
  rw [certifiedRow_83436]
  exact localizedResidualRow109300 χ

assert_axioms_only residualRow109300OrdinaryPrime_eq
assert_axioms_only localizedResidualRow109300
assert_axioms_only certifiedRow_83436
assert_axioms_only localizedResidualRow109300_at_certifiedIndex

#print residualRow109300OrdinaryPrime_eq
#print localizedResidualRow109300
#print certifiedRow_83436
#print localizedResidualRow109300_at_certifiedIndex
#print axioms residualRow109300OrdinaryPrime_eq
#print axioms localizedResidualRow109300
#print axioms certifiedRow_83436
#print axioms localizedResidualRow109300_at_certifiedIndex

end
end Elkies28.K28ResidualRow109300
