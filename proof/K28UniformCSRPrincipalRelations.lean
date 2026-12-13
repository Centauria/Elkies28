import K28LocalizedFiniteSparseSupport
import K28Audit.AxiomCheck

/-!
# Raw-CSR principal relations without retained coordinates or prime injectivity

The selected finite family is indexed by compact raw root certificates.  The
coefficient vector is embedded with `finiteExponents`, i.e. `Finsupp.mapDomain`.
Consequently coefficients over equal actual primes are added before comparison
with the principal valuation vector.  No raw-prime or selected-prime injectivity
is assumed.  Raw-coordinate injectivity is used only to reindex the decoded CSR
sum, not to identify distinct primes.  Small-prime cancellation and the exact
valuation/normalization inputs remain explicit.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28UniformCSRPrincipalRelations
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

/-- The rational prime below a raw prime is exactly the rational-prime field of
that actual raw column. -/
theorem below_rawPrime (c : Fin 92945) :
    below (rawPrime c) = (rawData.get (Fin.cast rawData_length.symm c)).rationalPrime := by
  change ((rawData.get (Fin.cast rawData_length.symm c)).prime.asIdeal.under ℤ).absNorm = _
  rw [← (rawData.get (Fin.cast rawData_length.symm c)).mem_primesOver.2.over,
    Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]

/-- Direct raw-coordinate form of the root-cert norm-factorization atom.  The
actual-prime identification `hprime` is indispensable: `RootCert.original` alone
is only an index field, not a proof about the corresponding raw-data column. -/
theorem rawPrincipalExponents_rawPrime_of_rootCert
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (cert : RootCert)
    (hprime : rawPrime cert.original = primeOfCert cert)
    (hb : ¬ (cert.p : ℤ) ∣ b)
    (hr : (a : ZMod cert.p) + (b : ZMod cert.p) * cert.r = 0) :
    rawPrincipalExponents a b hab (rawPrime cert.original) =
      ((Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs.factorization
        cert.p : ℕ) := by
  rw [hprime]
  exact rawPrincipalExponents_primeOfCert_eq_norm_factorization a b hab cert hb hr

/-- Kummer uniqueness at a root certificate, expressed using actual scaled
membership rather than an ordinary `Datum`. -/
theorem eq_primeOfCert_of_scaledRaw_mem
    (a b : ℤ) (cert : RootCert)
    (hb : ¬ (cert.p : ℤ) ∣ b)
    (hr : (a : ZMod cert.p) + (b : ZMod cert.p) * cert.r = 0)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (p : ℕ) (hp : p.Prime)
    (hv : below v = p) (hpc : p = cert.p)
    (hm : Elkies28.K28RowSixteen.scaledRaw a b ∈ v.asIdeal) :
    v = primeOfCert cert := by
  apply HeightOneSpectrum.ext
  by_contra hne
  have hunder : v.asIdeal.under ℤ = Ideal.span {(cert.p : ℤ)} := by
    calc
      _ = Ideal.span {(below v : ℤ)} := under_eq_span_below v
      _ = _ := by rw [hv, hpc]
  have hdiv : v.asIdeal ∣ Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  exact not_dvd_scaledRaw_of_ne_primeOfCert a b cert hb hr v.asIdeal
    v.isMaximal hunder hne hdiv

/-- Root-cert replacement for datum-based outside cancellation.  The norm cover
says that every non-small rational factor occurs at a root certificate; actual
membership then identifies the prime by Kummer uniqueness. -/
theorem outside_cancellation_of_rootCert_prime_cover {ι : Type*}
    (χ : Character) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (N : ℕ)
    (habsNorm : (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}).absNorm = N)
    (cert : ι → RootCert)
    (hb : ∀ j, ¬ ((cert j).p : ℤ) ∣ b)
    (hr : ∀ j, (a : ZMod (cert j).p) + (b : ZMod (cert j).p) * (cert j).r = 0)
    (hcover : ∀ {p : ℕ}, p.Prime → p ∣ N → SmallNine p ∨ ∃ j, p = (cert j).p)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∉ Set.range (fun j => primeOfCert (cert j))) :
    ((rawPrincipalExponents a b hab v : ZMod 2) • primeCharacter χ v) = 0 := by
  let p := below v
  have hp : p.Prime := below_prime v
  have hover : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
    simpa only [p] using under_eq_span_below v
  by_cases hs : SmallNine p
  · rw [primeCharacter_eq_zero_of_smallRationalPrime χ v p hp rfl hs]
    simp
  have hnc1 : ¬ p ∣ K28Cubic.c1.natAbs := by
    intro hc
    exact hs (smallNine_of_c1_dvd hp hc)
  have hc0 := count_c1Unit_zero_of_not_dvd v p hover hnc1
  have hscaled : scaledRawExponents a b hab v = 0 := by
    by_cases hn : p ∣ N
    · rcases hcover hp hn with hc | ⟨j, hj⟩
      · exact (hs hc).elim
      · by_cases hm : Elkies28.K28RowSixteen.scaledRaw a b ∈ v.asIdeal
        · exfalso
          apply hv
          refine ⟨j, ?_⟩
          exact (eq_primeOfCert_of_scaledRaw_mem a b (cert j) (hb j) (hr j)
            v p hp rfl hj hm).symm
        · exact scaledRawExponents_eq_zero_of_not_mem a b hab v hm
    · exact scaledRawExponents_eq_zero_of_not_dvd_absNorm a b hab N habsNorm v p hover hn
  rw [rawPrincipalExponents_eq_scaledRawExponents_sub_count_c1Unit, hscaled, hc0]
  simp

/-- Principal relation on an arbitrary finite family, with coefficients grouped
by actual prime.  In particular, no injectivity of `prime` is required.
`finiteExponents` is `mapDomain`, so its value at a prime is the sum of all row
coefficients in that prime's fibre. -/
theorem row_relation_of_principal_mapDomain_modTwo {ι : Type*} [Fintype ι]
    (χ : Character) (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K))
    (row : ι → ℤ) (e : HeightOneSpectrum (𝓞 K28Cubic.K) →₀ ℤ)
    (hprincipal : universalPi e = 0)
    (houtside : ∀ v ∈ e.support, v ∉ Set.range prime →
      (e v : ZMod 2) • primeCharacter χ v = 0)
    (hparity : ∀ v, v ∈ Set.range prime →
      (e v : ZMod 2) = (finiteExponents prime row v : ZMod 2)) :
    ∑ j, ((row j : ZMod 2) • χ (modTwoQuot _
      (ordinaryToSmall (Additive.ofMul (prime j).classGroupMk)))) = 0 := by
  let φ : Additive (ClassGroup (𝓞 K28Cubic.K)) →+ ZMod 2 :=
    Elkies28.K28LocalizedObstruction.ordinaryPullbackFunctional χ
  have hz : ∀ v, (((e - finiteExponents prime row) v : ℤ) : ZMod 2) •
      primeCharacter χ v = 0 := by
    intro v
    by_cases hv : v ∈ Set.range prime
    · simp only [Finsupp.sub_apply, Int.cast_sub, sub_smul]
      rw [hparity v hv, sub_self]
    · have hf0 : finiteExponents prime row v = 0 :=
        finiteExponents_apply_of_notMem_range prime row v hv
      by_cases he : v ∈ e.support
      · have hout := houtside v he hv
        simpa only [Finsupp.sub_apply, hf0, sub_zero] using hout
      · have he0 : e v = 0 := by
          by_contra hne
          exact he (Finsupp.mem_support_iff.mpr hne)
        simp [Finsupp.sub_apply, he0, hf0]
  have hd : φ (universalPi (e - finiteExponents prime row)) = 0 := by
    rw [universalPi_apply]
    simp only [Finsupp.sum, map_sum, map_zsmul]
    apply Finset.sum_eq_zero
    intro v hv
    simpa only [φ, Elkies28.K28LocalizedObstruction.ordinaryPullbackFunctional_apply,
      primeCharacter, Int.cast_smul_eq_zsmul (ZMod 2)] using hz v
  have he : φ (universalPi e) = 0 := by rw [hprincipal, map_zero]
  have hf : φ (universalPi (finiteExponents prime row)) = 0 := by
    simpa only [map_sub, he, map_zero, zero_sub, map_neg, neg_eq_zero] using hd
  rw [universalPi_finiteExponents] at hf
  simpa only [finitePi_apply, map_sum, map_zsmul, φ,
    Elkies28.K28LocalizedObstruction.ordinaryPullbackFunctional_apply,
    Int.cast_smul_eq_zsmul (ZMod 2)] using hf

/-- A decoded raw-CSR character relation indexed directly by `RootCert.original`.
The selected primes need not be injective; `hparity` compares their principal
valuations with the sums of signed coefficients over each actual-prime fibre.
Only the original raw coordinates must be injective for sum reindexing. -/
theorem decoded_raw_character_sum_zero_of_rootCert_mapDomain {ι : Type*} [Fintype ι]
    (χ : Character) (es : List Entry) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (N : ℕ)
    (habsNorm : (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}).absNorm = N)
    (cert : ι → RootCert)
    (hprime : ∀ j, rawPrime (cert j).original = primeOfCert (cert j))
    (hcoord : Function.Injective (fun j => (cert j).original))
    (hb : ∀ j, ¬ ((cert j).p : ℤ) ∣ b)
    (hr : ∀ j, (a : ZMod (cert j).p) + (b : ZMod (cert j).p) * (cert j).r = 0)
    (hcover : ∀ {p : ℕ}, p.Prime → p ∣ N → SmallNine p ∨ ∃ j, p = (cert j).p)
    (hparity : ∀ v, v ∈ Set.range (fun j => primeOfCert (cert j)) →
      (rawPrincipalExponents a b hab v : ZMod 2) =
        (finiteExponents (fun j => primeOfCert (cert j))
          (fun j => lookup es (cert j).original.val) v : ZMod 2))
    (hsmall : ∀ c : Fin 92945, lookup es c.val ≠ 0 →
      c ∉ Set.range (fun j => (cert j).original) → SmallRawCoordinate c) :
    ∑ c, lookup es c.val • primeCharacter χ (rawPrime c) = 0 := by
  let rawCoord : ι → Fin 92945 := fun j => (cert j).original
  let selectedPrime : ι → HeightOneSpectrum (𝓞 K28Cubic.K) :=
    fun j => primeOfCert (cert j)
  let row : ι → ℤ := fun j => lookup es (cert j).original.val
  let f : Fin 92945 → ZMod 2 := fun c =>
    (lookup es c.val : ZMod 2) • primeCharacter χ (rawPrime c)
  have hfzero : ∀ c, c ∉ Set.range rawCoord → f c = 0 := by
    intro c hc
    by_cases hz : lookup es c.val = 0
    · simp [f, hz]
    · obtain ⟨p, hp, hbelow, hnine⟩ := hsmall c hz (by simpa only [rawCoord] using hc)
      simp only [f]
      rw [primeCharacter_eq_zero_of_smallRationalPrime χ (rawPrime c) p hp hbelow hnine]
      simp
  have hrelation := row_relation_of_principal_mapDomain_modTwo χ selectedPrime row
    (rawPrincipalExponents a b hab) (rawPrincipalExponents_mem_ker a b hab)
    (fun v _ hv => outside_cancellation_of_rootCert_prime_cover χ a b hab N habsNorm
      cert hb hr hcover v hv) hparity
  have hselected : ∑ j, f (rawCoord j) = 0 := by
    have hrelation' : ∑ j, (row j : ZMod 2) • primeCharacter χ (selectedPrime j) = 0 := by
      simpa only [primeCharacter] using hrelation
    simpa only [f, rawCoord, selectedPrime, row, hprime] using hrelation'
  have hsum := sum_eq_sum_range_of_injective rawCoord hcoord f hfzero
  calc
    (∑ c, lookup es c.val • primeCharacter χ (rawPrime c)) = ∑ c, f c := by
      apply Finset.sum_congr rfl
      intro c _
      have hc : f c = lookup es c.val • primeCharacter χ (rawPrime c) := by
        simpa only [f] using Int.cast_smul_eq_zsmul (ZMod 2)
          (lookup es c.val) (primeCharacter χ (rawPrime c))
      exact hc.symm
    _ = ∑ j, f (rawCoord j) := hsum
    _ = 0 := hselected

/-- Actual source-matrix form of the raw-root/mapDomain relation.  This uses no
retained-coordinate enumeration and no injectivity certificate for the selected
actual primes. -/
theorem Amod_mulVec_characterEvaluation_of_rootCert_mapDomain {ι : Type*} [Fintype ι]
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (N : ℕ)
    (habsNorm : (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}).absNorm = N)
    (cert : ι → RootCert)
    (hprime : ∀ j, rawPrime (cert j).original = primeOfCert (cert j))
    (hcoord : Function.Injective (fun j => (cert j).original))
    (hb : ∀ j, ¬ ((cert j).p : ℤ) ∣ b)
    (hr : ∀ j, (a : ZMod (cert j).p) + (b : ZMod (cert j).p) * (cert j).r = 0)
    (hcover : ∀ {p : ℕ}, p.Prime → p ∣ N → SmallNine p ∨ ∃ j, p = (cert j).p)
    (i : Fin 149155) (es : List Entry)
    (hdecode : decode 131072 32 (FullData.rowCode i.val) = es)
    (hparity : ∀ v, v ∈ Set.range (fun j => primeOfCert (cert j)) →
      (rawPrincipalExponents a b hab v : ZMod 2) =
        (finiteExponents (fun j => primeOfCert (cert j))
          (fun j => lookup es (cert j).original.val) v : ZMod 2))
    (hsmall : ∀ c : Fin 92945, lookup es c.val ≠ 0 →
      c ∉ Set.range (fun j => (cert j).original) → SmallRawCoordinate c) :
    ∀ χ : Character, Amod.mulVec (characterEvaluation χ) i = 0 := by
  intro χ
  change (∑ j, ((FullData.A i j : ZMod 2) • characterEvaluation χ j) = 0)
  simp only [Int.cast_smul_eq_zsmul (ZMod 2)]
  change (∑ j, FullData.A.row i j • characterEvaluation χ j) = 0
  calc
    (∑ j, FullData.A.row i j • characterEvaluation χ j) =
        ∑ c, Elkies28.K28RetainedColumns.zeroExtend (FullData.A.row i) c •
          primeCharacter χ (rawPrime c) :=
      (raw_sum_zeroExtend_eval χ (FullData.A.row i)).symm
    _ = ∑ c, (Elkies28.PackedCSR.raw 131072 32 FullData.rowCode).row i c •
        primeCharacter χ (rawPrime c) := by
      rw [Elkies28.K28RetainedColumns.rawRow_eq_zero_extend i]
    _ = ∑ c, lookup (decode 131072 32 (FullData.rowCode i.val)) c.val •
        primeCharacter χ (rawPrime c) := rfl
    _ = ∑ c, lookup es c.val • primeCharacter χ (rawPrime c) := by rw [hdecode]
    _ = 0 := decoded_raw_character_sum_zero_of_rootCert_mapDomain χ es a b hab N
      habsNorm cert hprime hcoord hb hr hcover hparity hsmall

#print sig below_rawPrime
#print sig rawPrincipalExponents_rawPrime_of_rootCert
#print sig eq_primeOfCert_of_scaledRaw_mem
#print sig outside_cancellation_of_rootCert_prime_cover
#print sig row_relation_of_principal_mapDomain_modTwo
#print sig decoded_raw_character_sum_zero_of_rootCert_mapDomain
#print sig Amod_mulVec_characterEvaluation_of_rootCert_mapDomain

assert_axioms_only below_rawPrime
assert_axioms_only rawPrincipalExponents_rawPrime_of_rootCert
assert_axioms_only eq_primeOfCert_of_scaledRaw_mem
assert_axioms_only outside_cancellation_of_rootCert_prime_cover
assert_axioms_only row_relation_of_principal_mapDomain_modTwo
assert_axioms_only decoded_raw_character_sum_zero_of_rootCert_mapDomain
assert_axioms_only Amod_mulVec_characterEvaluation_of_rootCert_mapDomain

end
end Elkies28.K28UniformCSRPrincipalRelations
