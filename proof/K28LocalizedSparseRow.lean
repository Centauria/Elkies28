import K28SparseMain
import K28NonScalarOutsideCertificate
import K28LocalizedObstruction

/-!
# Localized modular relations from signed sparse CSR rows

The full sparse decoded character sum is reduced to the genuinely selected raw
coordinates.  Every other nonzero decoded coordinate needs an explicit small
rational-prime certificate for its actual `rawPrime`; deletion itself is never a
vanishing proof.  Selected coefficients are literal integer equalities with the
raw principal valuations.

The principal relation is consumed only by `row_relation_of_principal_modTwo`.
Thus neither the sparse ordinary class sum nor `ordinaryPi (FullData.A.row i) = 0`
is assumed or concluded.  No global raw/ordinary prime injectivity is used.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28LocalizedSparseRow
noncomputable section
open scoped Classical

open Elkies28.PackedCSR Elkies28.K28OrdinaryPresentation
open Elkies28.K28RetainedColumns Elkies28.K28RawAssembly Elkies28.K28SparseRowAssembly
open Elkies28.K28RawPrincipalRelations Elkies28.K28LocalizedRawRelations
open Elkies28.K28RootDatum Elkies28.K28NormParity
open Elkies28.K28LocalizedMod2Characters Elkies28.K28LocalizedPrincipalRelations
open Elkies28.K28TwoLocal Elkies28.K28NonScalarOutsideCertificate

/-- The nine genuine small rational primes in the localized bad-prime fibre. -/
def SmallNine (p : ℕ) : Prop :=
  p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨
    p = 19 ∨ p = 48463

/-- The seven leading-coefficient factors are among the actual nine small primes. -/
theorem smallNine_of_c1_dvd {p : ℕ} (hp : p.Prime) (h : p ∣ K28Cubic.c1.natAbs) :
    SmallNine p := by
  rcases c1_prime_dvd hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [SmallNine]

/-- Outside cancellation with an explicit cover by all nine small primes, rather
than only the seven factors of `c1`.  This is important for rows whose scaled
norm also has a 3 or 48463 factor. -/
theorem outside_cancellation_of_prime_cover_with_small {ι : Type*}
    (χ : Character) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (N : ℕ)
    (habsNorm : (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}).absNorm = N)
    (datum : ι → Datum) (selected : ι → HeightOneSpectrum (𝓞 K28Cubic.K))
    (hselected : ∀ i, selected i = (datum i).primeIdeal)
    (hmem : ∀ i, Elkies28.K28RowSixteen.scaledRaw a b ∈ (datum i).primeIdeal.asIdeal)
    (hb : ∀ i, ¬((datum i).rationalPrime : ℤ) ∣ b)
    (hcover : ∀ {p : ℕ}, p.Prime → p ∣ N →
      SmallNine p ∨ ∃ i, p = (datum i).rationalPrime)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (hv : v ∉ Set.range selected) :
    ((rawPrincipalExponents a b hab v : ZMod 2) • primeCharacter χ v) = 0 := by
  let p := below v
  have hp : p.Prime := below_prime v
  have hover : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
    simpa only [p] using under_eq_span_below v
  by_cases hs : SmallNine p
  · rw [primeCharacter_eq_zero_of_smallRationalPrime χ v p hp rfl hs]
    simp
  have hnc1 : ¬p ∣ K28Cubic.c1.natAbs := by
    intro hc
    exact hs (smallNine_of_c1_dvd hp hc)
  have hc0 := count_c1Unit_zero_of_not_dvd v p hover hnc1
  have hscaled : scaledRawExponents a b hab v = 0 := by
    by_cases hn : p ∣ N
    · rcases hcover hp hn with hc | ⟨i, hi⟩
      · exact (hs hc).elim
      · by_cases hm : Elkies28.K28RowSixteen.scaledRaw a b ∈ v.asIdeal
        · exfalso
          apply hv
          refine ⟨i, (hselected i).trans ?_⟩
          exact (eq_datum_of_scaledRaw_mem a b v p hp rfl hm (datum i) hi
            (by rw [hi]; exact hb i) (hmem i)).symm
        · exact scaledRawExponents_eq_zero_of_not_mem a b hab v hm
    · exact scaledRawExponents_eq_zero_of_not_dvd_absNorm a b hab N habsNorm v p hover hn
  rw [rawPrincipalExponents_eq_scaledRawExponents_sub_count_c1Unit, hscaled, hc0]
  simp

/-- Evaluation of the genuine zero-extension class-sum identity.  This is an
additive-character evaluation, not an assertion that the underlying integer
class sum vanishes. -/
theorem raw_sum_zeroExtend_eval (χ : Character) (x : Fin 92638 → ℤ) :
    ∑ c, zeroExtend x c • primeCharacter χ (rawPrime c) =
      ∑ j, x j • characterEvaluation χ j := by
  let φ : Additive (ClassGroup (𝓞 K28Cubic.K)) →+ ZMod 2 :=
    Elkies28.K28LocalizedObstruction.ordinaryPullbackFunctional χ
  have h := congrArg φ (Elkies28.K28RawAssembly.raw_sum_zeroExtend x)
  simpa only [φ, map_sum, map_zsmul, rawClass, ordinaryClass,
    characterEvaluation_apply, localizedModTwo, primeCharacter,
    Elkies28.K28LocalizedObstruction.ordinaryPullbackFunctional_apply,
    Int.cast_smul_eq_zsmul (ZMod 2)] using h

/-- Reindex a finite sum to an injective selected family when every other term is
zero.  No injectivity of raw primes is involved. -/
theorem sum_eq_sum_range_of_injective {ι κ M : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid M] (s : ι → κ) (hinj : Function.Injective s) (f : κ → M)
    (hzero : ∀ k, k ∉ Set.range s → f k = 0) :
    ∑ k, f k = ∑ i, f (s i) := by
  classical
  have hfilter : (Finset.univ.filter (fun k => k ∈ Set.range s)) = Finset.univ.image s := by
    ext k
    simp
  calc
    ∑ k, f k = ∑ k ∈ Finset.univ.filter (fun k => k ∈ Set.range s), f k := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hnot
      apply hzero
      simpa using hnot
    _ = ∑ k ∈ Finset.univ.image s, f k := by rw [hfilter]
    _ = ∑ i, f (s i) := Finset.sum_image (fun a _ b _ h => hinj h)

/-- The actual decoded raw-coordinate sum vanishes after the genuine small-prime
transport and the selected raw-principal relation.  `hsmall` concerns every
nonzero decoded coefficient outside the selected *raw coordinates*; the finite
selected prime injectivity implies their coordinate injectivity, not conversely. -/
theorem decoded_raw_character_sum_zero_of_principal {ι : Type*} [Fintype ι]
    (χ : Character) (es : List Entry) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (N : ℕ)
    (habsNorm : (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}).absNorm = N)
    (datum : ι → Datum) (retained : ι → Fin 92638)
    (hprime : ∀ j, ordinaryPrime (retained j) = (datum j).primeIdeal)
    (hinj : Function.Injective (fun j => ordinaryPrime (retained j)))
    (hmem : ∀ j, Elkies28.K28RowSixteen.scaledRaw a b ∈ (datum j).primeIdeal.asIdeal)
    (hb : ∀ j, ¬((datum j).rationalPrime : ℤ) ∣ b)
    (hcover : ∀ {p : ℕ}, p.Prime → p ∣ N →
      SmallNine p ∨ ∃ j, p = (datum j).rationalPrime)
    (hselected_coeff : ∀ j, lookup es (FullData.keep (retained j)).val =
      rawPrincipalExponents a b hab (datum j).primeIdeal)
    (hsmall : ∀ c : Fin 92945, lookup es c.val ≠ 0 →
      c ∉ Set.range (fun j => FullData.keep (retained j)) →
      ∃ p : ℕ, p.Prime ∧ below (rawPrime c) = p ∧ SmallNine p) :
    ∑ c, lookup es c.val • primeCharacter χ (rawPrime c) = 0 := by
  let rawCoord : ι → Fin 92945 := fun j => FullData.keep (retained j)
  let f : Fin 92945 → ZMod 2 := fun c =>
    (lookup es c.val : ZMod 2) • primeCharacter χ (rawPrime c)
  have hrawinj : Function.Injective rawCoord := by
    intro j l h
    apply hinj
    exact congrArg rawPrime h
  have hfzero : ∀ c, c ∉ Set.range rawCoord → f c = 0 := by
    intro c hc
    by_cases hz : lookup es c.val = 0
    · simp [f, hz]
    · obtain ⟨p, hp, hbelow, hnine⟩ := hsmall c hz (by simpa only [rawCoord] using hc)
      simp only [f]
      rw [primeCharacter_eq_zero_of_smallRationalPrime χ (rawPrime c) p hp hbelow hnine]
      simp
  have hrelation := row_relation_of_principal_modTwo χ
    (fun j => ordinaryPrime (retained j)) hinj
    (fun j => lookup es (FullData.keep (retained j)).val)
    (rawPrincipalExponents a b hab) (rawPrincipalExponents_mem_ker a b hab)
    (fun v _ hv => outside_cancellation_of_prime_cover_with_small χ a b hab N habsNorm
      datum (fun j => ordinaryPrime (retained j)) hprime hmem hb hcover v hv)
    (fun j => by rw [hprime j, hselected_coeff j])
  have hselected : ∑ j, f (rawCoord j) = 0 := by
    have hrelation' : ∑ j, (lookup es (FullData.keep (retained j)).val : ZMod 2) •
        primeCharacter χ (ordinaryPrime (retained j)) = 0 := by
      simpa only [primeCharacter] using hrelation
    simpa only [f, rawCoord, ordinaryPrime] using hrelation'
  have hsum := sum_eq_sum_range_of_injective rawCoord hrawinj f hfzero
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

/-- One literal signed decoded CSR row gives the actual localized modular row
constraint.  The ordinary integer relation is not an input. -/
theorem Amod_mulVec_characterEvaluation_of_decoded_sparse_row {ι : Type*} [Fintype ι]
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (N : ℕ)
    (habsNorm : (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}).absNorm = N)
    (datum : ι → Datum) (retained : ι → Fin 92638)
    (hprime : ∀ j, ordinaryPrime (retained j) = (datum j).primeIdeal)
    (hinj : Function.Injective (fun j => ordinaryPrime (retained j)))
    (hmem : ∀ j, Elkies28.K28RowSixteen.scaledRaw a b ∈ (datum j).primeIdeal.asIdeal)
    (hb : ∀ j, ¬((datum j).rationalPrime : ℤ) ∣ b)
    (hcover : ∀ {p : ℕ}, p.Prime → p ∣ N →
      SmallNine p ∨ ∃ j, p = (datum j).rationalPrime)
    (i : Fin 149155) (es : List Entry)
    (hdecode : decode 131072 32 (FullData.rowCode i.val) = es)
    (hselected_coeff : ∀ j, lookup es (FullData.keep (retained j)).val =
      rawPrincipalExponents a b hab (datum j).primeIdeal)
    (hsmall : ∀ c : Fin 92945, lookup es c.val ≠ 0 →
      c ∉ Set.range (fun j => FullData.keep (retained j)) →
      ∃ p : ℕ, p.Prime ∧ below (rawPrime c) = p ∧ SmallNine p) :
    ∀ χ : Character, Amod.mulVec (characterEvaluation χ) i = 0 := by
  intro χ
  change (∑ j, ((FullData.A i j : ZMod 2) • characterEvaluation χ j) = 0)
  simp only [Int.cast_smul_eq_zsmul (ZMod 2)]
  change (∑ j, FullData.A.row i j • characterEvaluation χ j) = 0
  calc
    (∑ j, FullData.A.row i j • characterEvaluation χ j) =
        ∑ c, zeroExtend (FullData.A.row i) c • primeCharacter χ (rawPrime c) :=
      (raw_sum_zeroExtend_eval χ (FullData.A.row i)).symm
    _ = ∑ c, (Elkies28.PackedCSR.raw 131072 32 FullData.rowCode).row i c •
        primeCharacter χ (rawPrime c) := by
      rw [Elkies28.K28RetainedColumns.rawRow_eq_zero_extend i]
    _ = ∑ c, lookup (decode 131072 32 (FullData.rowCode i.val)) c.val •
        primeCharacter χ (rawPrime c) := rfl
    _ = ∑ c, lookup es c.val • primeCharacter χ (rawPrime c) := by
      rw [hdecode]
    _ = 0 := decoded_raw_character_sum_zero_of_principal χ es a b hab N habsNorm
      datum retained hprime hinj hmem hb hcover hselected_coeff hsmall

#print sig SmallNine
#print sig outside_cancellation_of_prime_cover_with_small
#print sig raw_sum_zeroExtend_eval
#print sig sum_eq_sum_range_of_injective
#print sig decoded_raw_character_sum_zero_of_principal
#print sig Amod_mulVec_characterEvaluation_of_decoded_sparse_row

assert_axioms_only smallNine_of_c1_dvd
assert_axioms_only outside_cancellation_of_prime_cover_with_small
assert_axioms_only raw_sum_zeroExtend_eval
assert_axioms_only sum_eq_sum_range_of_injective
assert_axioms_only decoded_raw_character_sum_zero_of_principal
assert_axioms_only Amod_mulVec_characterEvaluation_of_decoded_sparse_row

end
end Elkies28.K28LocalizedSparseRow

#print sig Elkies28.K28LocalizedSparseRow.decoded_raw_character_sum_zero_of_principal
#print sig Elkies28.K28LocalizedSparseRow.Amod_mulVec_characterEvaluation_of_decoded_sparse_row
#print axioms Elkies28.K28LocalizedSparseRow.decoded_raw_character_sum_zero_of_principal
#print axioms Elkies28.K28LocalizedSparseRow.Amod_mulVec_characterEvaluation_of_decoded_sparse_row
