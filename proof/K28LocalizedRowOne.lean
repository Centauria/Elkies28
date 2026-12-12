import K28LocalizedSparseRow
import K28LocalizedFiniteSparseSupport
import K28NonScalarOutsideCertificate
import KrylovData.Tables.PivotRow
import K28Audit.AxiomCheck

/-!
# Second controlled non-scalar localized row

The source row is matrix row 1.  Its 23 nonzero raw entries comprise ten
small-prime entries and thirteen actual selected root datums.  Retained and raw
coordinates are identified through `FullData.keep`, not assumed identical.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28LocalizedRowOne

noncomputable section
open scoped Classical
open Elkies28.K28OrdinaryPresentation Elkies28.K28PrimeThree
open Elkies28.K28CompactRoot Elkies28.K28CompactRoot.RawRoot
open Elkies28.K28RawPrincipalRelations Elkies28.K28LocalizedRawRelations
open Elkies28.K28ValuationAtoms Elkies28.K28RootDatum
open Elkies28.K28LinearFactorNorm Elkies28.K28LocalizedMod2Characters
open Elkies28.K28LocalizedPrincipalRelations Elkies28.K28TwoLocal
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

private def a1 : ℤ := -14792492632496
private def b1 : ℤ := 5
private theorem hab1 : a1 ≠ 0 ∨ b1 ≠ 0 := Or.inr (by decide : b1 ≠ 0)

/-- The actual 23-entry signed-field encoding of source matrix row one. -/
private def rowOneEntries : List Entry :=
  [(0,2), (1,21), (2,2), (6,5), (8,5), (9,3), (10,5), (12,5), (13,3), (14,2),
    (25,2), (41,2), (92,2), (113,2), (215,2), (355,2), (1387,2), (2909,2),
    (13346,2), (15644,2), (19120,2), (32092,2), (51875,2)]

/-- Raw coordinates of the thirteen non-small selected factors. -/
def rowOneRawCoord : Fin 13 → Fin 92945 :=
  ![25, 41, 92, 113, 215, 355, 1387, 2909, 13346, 15644, 19120, 32092, 51875]

/-- Actual retained coordinates; observe that the last differs from raw 51875. -/
def rowOneRetained : Fin 13 → Fin 92638 :=
  ![25, 41, 92, 113, 215, 355, 1387, 2909, 13346, 15644, 19120, 32092, 51866]

/-- Actual root-labelled raw datums for all thirteen selected factors. -/
def rowOneDatum : Fin 13 → Datum := ![
  Elkies28.K28R000.datum010, Elkies28.K28R000.datum026,
  Elkies28.K28R000.datum077, Elkies28.K28R000.datum098,
  Elkies28.K28R001.datum000, Elkies28.K28R001.datum140,
  Elkies28.K28R006.datum172, Elkies28.K28R014.datum094,
  Elkies28.K28R066.datum129, Elkies28.K28R078.datum027,
  Elkies28.K28Q004.datum103, Elkies28.K28Q036.datum275,
  Elkies28.K28Z004.datum458]

/-- The exact rational primes, read from the root datums and checked below. -/
private def rowOneRationalPrime : Fin 13 → ℕ :=
  ![67, 139, 433, 577, 1153, 2357, 11719, 26737, 143629, 170497, 214031, 377963, 638893]

/-- Exact total absolute norm, including the new small factor 3 and 19^3. -/
private def rowOneNormNat : ℕ :=
  2^21 * 3^1 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 * 19^3 *
    67^1 * 139^1 * 433^1 * 577^1 * 1153^1 * 2357^1 * 11719^1 * 26737^1 *
    143629^1 * 170497^1 * 214031^1 * 377963^1 * 638893^1

private def rowIntegral : 𝓞 K28Cubic.K :=
  (((a1 * K28Cubic.c1 - b1 * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (b1 : 𝓞 K28Cubic.K) * theta

private theorem rowIntegral_eq_scaled : rowIntegral = Elkies28.K28RowSixteen.scaledRaw a1 b1 := rfl

private theorem norm_rowIntegral : Algebra.norm ℤ rowIntegral = -(rowOneNormNat : ℤ) := by
  rw [rowIntegral, norm_sub_mul_theta]
  norm_num [a1, b1, rowOneNormNat, linearNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem norm_scaled : Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a1 b1) =
    -(rowOneNormNat : ℤ) := by
  rw [← rowIntegral_eq_scaled]
  exact norm_rowIntegral

private theorem absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a1 b1}).absNorm = rowOneNormNat := by
  rw [Ideal.absNorm_span_singleton, ← rowIntegral_eq_scaled, norm_rowIntegral]
  simp

private theorem datum_rawColumn (i : Fin 13) :
    (rowOneDatum i).rawColumn = (rowOneRawCoord i).val := by
  fin_cases i <;> rfl

private theorem datum_hcol (i : Fin 13) : (rowOneDatum i).rawColumn < 92945 := by
  rw [datum_rawColumn]
  exact (rowOneRawCoord i).isLt

private def cert (i : Fin 13) : RootCert := certOfDatum (rowOneDatum i) (datum_hcol i)

private theorem datum_prime (i : Fin 13) :
    (rowOneDatum i).rationalPrime = rowOneRationalPrime i := by
  fin_cases i <;> rfl

private theorem cert_p (i : Fin 13) : (cert i).p = rowOneRationalPrime i := datum_prime i

private theorem cert_hb (i : Fin 13) : ¬((cert i).p : ℤ) ∣ b1 := by
  rw [cert_p]
  fin_cases i <;> norm_num [b1, rowOneRationalPrime]

private theorem cert_hr (i : Fin 13) :
    (a1 : ZMod (cert i).p) + (b1 : ZMod (cert i).p) * (cert i).r = 0 := by
  fin_cases i <;> norm_num [cert, rowOneDatum, certOfDatum, a1, b1] <;> decide +kernel

private theorem datum_norm_dvd (i : Fin 13) : (rowOneDatum i).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a1 b1)).natAbs := by
  rw [norm_scaled, datum_prime i]
  fin_cases i <;> norm_num [rowOneNormNat, rowOneRationalPrime]

private theorem datum_hb (i : Fin 13) : ¬((rowOneDatum i).rationalPrime : ℤ) ∣ b1 :=
  cert_hb i

private theorem datum_hr (i : Fin 13) : (a1 : ZMod (rowOneDatum i).rationalPrime) +
    (b1 : ZMod (rowOneDatum i).rationalPrime) *
      ((rowOneDatum i).rawRoot : ZMod (rowOneDatum i).rationalPrime) = 0 :=
  cert_hr i

/-- Every selected datum has the actual root/membership property needed by the
sparse certificate. -/
private theorem datum_mem (i : Fin 13) : Elkies28.K28RowSixteen.scaledRaw a1 b1 ∈
    (rowOneDatum i).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd a1 b1 hab1 (rowOneDatum i) (datum_hcol i)
    (datum_hb i) (datum_hr i) (datum_norm_dvd i)

private theorem raw_at_cert (i : Fin 13) : rawPrincipalExponents a1 b1 hab1
    (primeOfCert (cert i)) = 1 := by
  apply rawPrincipalExponents_primeOfCert_of_norm a1 b1 hab1 (cert i)
    (cert_hb i) (cert_hr i) 1
  · rw [cert_p, norm_scaled]
    fin_cases i <;> norm_num [rowOneNormNat, rowOneRationalPrime]
  · rw [cert_p, norm_scaled]
    fin_cases i <;> norm_num [rowOneNormNat, rowOneRationalPrime]

private theorem raw_at_datum (i : Fin 13) :
    rawPrincipalExponents a1 b1 hab1 (rowOneDatum i).primeIdeal = 1 := by
  rw [← primeOfCert_certOfDatum (rowOneDatum i) (datum_hcol i)]
  exact raw_at_cert i

/-- This equality looks up the actual original raw datum, not just its label. -/
private theorem rawPrime_eq (i : Fin 13) :
    rawPrime (rowOneRawCoord i) = (rowOneDatum i).primeIdeal := by
  fin_cases i <;> rfl

private theorem keep_eq (i : Fin 13) :
    FullData.keep (rowOneRetained i) = rowOneRawCoord i := by
  fin_cases i <;> decide +kernel

/-- Identification of the actual retained ordinary prime with the raw datum. -/
theorem rowOneOrdinaryPrime_eq (i : Fin 13) :
    ordinaryPrime (rowOneRetained i) = (rowOneDatum i).primeIdeal := by
  rw [ordinaryPrime, keep_eq]
  exact rawPrime_eq i

private theorem rationalPrime_inj {i j : Fin 13}
    (h : (rowOneDatum i).primeIdeal = (rowOneDatum j).primeIdeal) :
    (rowOneDatum i).rationalPrime = (rowOneDatum j).rationalPrime := by
  have hu : Ideal.span {((rowOneDatum i).rationalPrime : ℤ)} =
      Ideal.span {((rowOneDatum j).rationalPrime : ℤ)} := by
    calc
      _ = (rowOneDatum i).primeIdeal.asIdeal.under ℤ :=
        (rowOneDatum i).primeIdeal_mem.2.over
      _ = (rowOneDatum j).primeIdeal.asIdeal.under ℤ := by rw [h]
      _ = _ := (rowOneDatum j).primeIdeal_mem.2.over.symm
  have habs := congrArg Ideal.absNorm hu
  simpa only [Ideal.absNorm_span_natCast, Module.finrank_self, pow_one] using habs

/-- Only injectivity of this actual thirteen-element family is asserted. -/
private theorem ordinary_injective :
    Function.Injective (fun i => ordinaryPrime (rowOneRetained i)) := by
  intro i j h
  have hp : (rowOneDatum i).rationalPrime = (rowOneDatum j).rationalPrime := by
    apply rationalPrime_inj
    rw [← rowOneOrdinaryPrime_eq i, ← rowOneOrdinaryPrime_eq j]
    exact h
  rw [datum_prime i, datum_prime j] at hp
  fin_cases i <;> fin_cases j <;> norm_num [rowOneRationalPrime] at hp <;> rfl

/-- Norm-admitting rational primes, supplied by exact finite arithmetic. -/
private theorem prime_cover (p : ℕ) (hp : p.Prime) (h : p ∣ rowOneNormNat) :
    p ∣ K28Cubic.c1.natAbs ∨ p = 3 ∨ ∃ i, p = (rowOneDatum i).rationalPrime := by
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
  have hfactor : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
      p = 67 ∨ p = 139 ∨ p = 433 ∨ p = 577 ∨ p = 1153 ∨ p = 2357 ∨ p = 11719 ∨
      p = 26737 ∨ p = 143629 ∨ p = 170497 ∨ p = 214031 ∨ p = 377963 ∨ p = 638893 := by
    simpa only [rowOneNormNat, hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 7) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 3) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 67) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 139) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 433) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 577) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1153) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 2357) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11719) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 26737) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 143629) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 170497) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 214031) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 377963) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 638893) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 67),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 139),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 433),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 577),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1153),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2357),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11719),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 26737),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 143629),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 170497),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 214031),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 377963),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 638893), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inr (Or.inr ⟨0, by rw [datum_prime]; norm_num [rowOneRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨1, by rw [datum_prime]; norm_num [rowOneRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨2, by rw [datum_prime]; norm_num [rowOneRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨3, by rw [datum_prime]; norm_num [rowOneRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨4, by rw [datum_prime]; norm_num [rowOneRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨5, by rw [datum_prime]; norm_num [rowOneRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨6, by rw [datum_prime]; norm_num [rowOneRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨7, by rw [datum_prime]; norm_num [rowOneRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨8, by rw [datum_prime]; norm_num [rowOneRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨9, by rw [datum_prime]; norm_num [rowOneRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨10, by rw [datum_prime]; norm_num [rowOneRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨11, by rw [datum_prime]; norm_num [rowOneRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨12, by rw [datum_prime]; norm_num [rowOneRationalPrime]⟩)

private theorem smallNine_cover {p : ℕ} (hp : p.Prime) (h : p ∣ rowOneNormNat) :
    SmallNine p ∨ ∃ i, p = (rowOneDatum i).rationalPrime := by
  rcases prime_cover p hp h with hc | rfl | hs
  · exact Or.inl (smallNine_of_c1_dvd hp hc)
  · exact Or.inl (by simp [SmallNine])
  · exact Or.inr hs

/-- Exact source-row CSR equality, including the signs of the small entries. -/
private theorem rowOne_decode : decode 131072 32 (FullData.rowCode 1) = rowOneEntries := by
  decide +kernel

/-- Selected raw coefficients are all exactly the raw fractional valuation one. -/
private theorem selected_coeff (j : Fin 13) : lookup rowOneEntries
    (FullData.keep (rowOneRetained j)).val =
      (rawPrincipalExponents a1 b1 hab1 (rowOneDatum j).primeIdeal : ℤ) := by
  rw [keep_eq, raw_at_datum]
  fin_cases j <;> decide +kernel

private theorem below_raw (c : Fin 92945) :
    below (rawPrime c) = (rawData.get (Fin.cast rawData_length.symm c)).rationalPrime := by
  change ((rawData.get (Fin.cast rawData_length.symm c)).prime.asIdeal.under ℤ).absNorm = _
  rw [← (rawData.get (Fin.cast rawData_length.symm c)).mem_primesOver.2.over,
    Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]

/-- The other ten nonzero raw entries, with their real small rational primes. -/
private def rowOneBad : Fin 10 → Fin 92945 := ![0, 1, 2, 6, 8, 9, 10, 12, 13, 14]
private def rowOneBadPrime : Fin 10 → ℕ := ![2, 2, 3, 5, 7, 11, 13, 17, 19, 19]

private theorem rowOneBad_certified (j : Fin 10) : (rowOneBadPrime j).Prime ∧
    below (rawPrime (rowOneBad j)) = rowOneBadPrime j ∧ SmallNine (rowOneBadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [rowOneBadPrime], ?_, by norm_num [rowOneBadPrime, SmallNine]⟩ <;>
    rw [below_raw] <;> rfl

private theorem rowOneEntries_bound : ∀ e ∈ rowOneEntries, e.1 < 92945 := by
  decide +kernel

/-- The exact finite support partition.  Every selected disjunct uses the
actual `keep` certificate; none is an assumed raw=retained equality. -/
private theorem rowOneEntries_support : ∀ e ∈ rowOneEntries,
    (∃ j, e.1 = (FullData.keep (rowOneRetained j)).val) ∨
      (∃ j, e.1 = (rowOneBad j).val) := by
  intro e he
  simp only [rowOneEntries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-- The localized row relation is for source matrix row one itself. -/
theorem localizedRowOne (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (1 : Fin 149155) = 0 := by
  exact Elkies28.K28LocalizedFiniteSparseSupport.Amod_mulVec_characterEvaluation_of_finite_bad_support
    a1 b1 hab1 rowOneNormNat absNorm_scaled rowOneDatum rowOneRetained
    rowOneOrdinaryPrime_eq ordinary_injective datum_mem cert_hb smallNine_cover
    (1 : Fin 149155) rowOneEntries rowOne_decode selected_coeff
    rowOneBad rowOneBadPrime rowOneBad_certified rowOneEntries_bound rowOneEntries_support χ

/-- Independent literal lookup: the Krylov pivot candidate points to source 1.
This is not used as a substitute for matrix row 1 in `localizedRowOne`. -/
theorem pivotCandidate57766_sourceRow_one : KrylovData.pivotRow 57766 = 1 := by
  decide +kernel

assert_axioms_only rowOneOrdinaryPrime_eq
assert_axioms_only localizedRowOne
assert_axioms_only pivotCandidate57766_sourceRow_one

#print localizedRowOne
#print pivotCandidate57766_sourceRow_one

end
end Elkies28.K28LocalizedRowOne
