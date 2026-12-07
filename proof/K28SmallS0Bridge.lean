import K28SmallBadLocalization
import K28LargeRamifiedFactorCover

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28SmallLocalization

noncomputable section

open scoped Classical
open Elkies28.FactorRingTransport
open Elkies28.K28SmallResidueTwo
open Elkies28.K28SmallResidueTwo.Factor
open Elkies28.K28RepeatedLiteral

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : Module.IsTorsionFree (𝓞 ℚ) FactorIntegers :=
  ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

private lemma eq_place_of_natGenerator_eq (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 ℚ))
    (h : Rat.HeightOneSpectrum.natGenerator v = p) : v = place p hp := by
  apply Rat.HeightOneSpectrum.primesEquiv.injective
  apply Subtype.ext
  change Rat.HeightOneSpectrum.natGenerator v =
    Rat.HeightOneSpectrum.natGenerator (place p hp)
  rw [h, natGenerator_place]

/-- The rational support used in this member's small fibre set is exactly the
complement in the twelve bad rational primes used by the large-ramified cover. -/
theorem smallRationalPrimes_eq_smallRationalPlaces :
    smallRationalPrimes = Elkies28.LargeRamifiedFactorCover.smallRationalPlaces := by
  ext v
  constructor
  · intro hv
    change Rat.HeightOneSpectrum.natGenerator v = 2 ∨
      Rat.HeightOneSpectrum.natGenerator v = 3 ∨
      Rat.HeightOneSpectrum.natGenerator v = 5 ∨
      Rat.HeightOneSpectrum.natGenerator v = 7 ∨
      Rat.HeightOneSpectrum.natGenerator v = 11 ∨
      Rat.HeightOneSpectrum.natGenerator v = 13 ∨
      Rat.HeightOneSpectrum.natGenerator v = 17 ∨
      Rat.HeightOneSpectrum.natGenerator v = 19 ∨
      Rat.HeightOneSpectrum.natGenerator v = 48463 at hv
    have hbad : v ∈ ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) := by
      rw [Elkies28.BadPrimePlaces.mem_badPrimes_iff_natGenerator_dvd]
      rcases hv with h | h | h | h | h | h | h | h | h <;>
        rw [h] <;> decide
    refine ⟨hbad, ?_⟩
    have hn20650099 : Rat.HeightOneSpectrum.natGenerator v ≠ 20650099 := by
      rcases hv with h | h | h | h | h | h | h | h | h <;>
        rw [h] <;> decide
    have hnP1 : Rat.HeightOneSpectrum.natGenerator v ≠ ElkiesBK.P1 := by
      rcases hv with h | h | h | h | h | h | h | h | h <;>
        rw [h] <;> decide
    have hnP2 : Rat.HeightOneSpectrum.natGenerator v ≠ ElkiesBK.P2 := by
      rcases hv with h | h | h | h | h | h | h | h | h <;>
        rw [h] <;> decide
    intro hlarge
    simp only [Elkies28.LargeRamifiedFactorCover.largeRationalPlaces,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hlarge
    rcases hlarge with hlarge | hlarge | hlarge
    · have hn := congrArg (fun w : HeightOneSpectrum (𝓞 ℚ) =>
        Rat.HeightOneSpectrum.natGenerator w) hlarge
      rw [natGenerator_place] at hn
      exact hn20650099 hn
    · have hn := congrArg (fun w : HeightOneSpectrum (𝓞 ℚ) =>
        Rat.HeightOneSpectrum.natGenerator w) hlarge
      rw [natGenerator_place] at hn
      exact hnP1 hn
    · have hn := congrArg (fun w : HeightOneSpectrum (𝓞 ℚ) =>
        Rat.HeightOneSpectrum.natGenerator w) hlarge
      rw [natGenerator_place] at hn
      exact hnP2 hn
  · rintro ⟨hbad, hlarge⟩
    have hp : (⟨Rat.HeightOneSpectrum.natGenerator v,
        Rat.HeightOneSpectrum.prime_natGenerator v⟩ :
        Elkies28.BadPrimePlaces.RationalPrime) ∈ Elkies28.BadPrimePlaces.badPrimeList := by
      rw [Elkies28.BadPrimePlaces.mem_badPrimeList_iff_dvd]
      exact Elkies28.BadPrimePlaces.mem_badPrimes_iff_natGenerator_dvd.mp hbad
    simp only [Elkies28.BadPrimePlaces.badPrimeList, List.mem_cons,
      List.not_mem_nil, or_false, Subtype.ext_iff] at hp
    change Rat.HeightOneSpectrum.natGenerator v = 2 ∨
      Rat.HeightOneSpectrum.natGenerator v = 3 ∨
      Rat.HeightOneSpectrum.natGenerator v = 5 ∨
      Rat.HeightOneSpectrum.natGenerator v = 7 ∨
      Rat.HeightOneSpectrum.natGenerator v = 11 ∨
      Rat.HeightOneSpectrum.natGenerator v = 13 ∨
      Rat.HeightOneSpectrum.natGenerator v = 17 ∨
      Rat.HeightOneSpectrum.natGenerator v = 19 ∨
      Rat.HeightOneSpectrum.natGenerator v = 48463
    rcases hp with h | h | h | h | h | h | h | h | h | h20650099 | hP1 | hP2
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    · exfalso
      apply hlarge
      rw [eq_place_of_natGenerator_eq 20650099 (by norm_num) v h20650099]
      simp [Elkies28.LargeRamifiedFactorCover.largeRationalPlaces]
    · exfalso
      apply hlarge
      rw [eq_place_of_natGenerator_eq ElkiesBK.P1 Elkies28.Pratt.prime_P1 v hP1]
      simp [Elkies28.LargeRamifiedFactorCover.largeRationalPlaces]
    · exfalso
      apply hlarge
      rw [eq_place_of_natGenerator_eq ElkiesBK.P2 Elkies28.Pratt.prime_P2 v hP2]
      simp [Elkies28.LargeRamifiedFactorCover.largeRationalPlaces]

/-- The two independently constructed small localization sets are equal. -/
theorem smallBadPlaces_eq_smallPlaces :
    smallBadPlaces = Elkies28.LargeRamifiedFactorCover.smallPlaces := by
  change Elkies28.NormalFactor.FactorPrimesAbove ElkiesDescent.e28Normal
    smallRationalPrimes Elkies28.E28Norm.e28Factor =
      Elkies28.LargeRamifiedFactorCover.smallPlaces
  rw [Elkies28.LargeRamifiedFactorCover.smallPlaces_eq_factorPrimesAbove,
    smallRationalPrimes_eq_smallRationalPlaces]

/-- Rank transport on the literal `smallPlaces` used by the large-ramified
kernel theorem, not merely on an isomorphic alternative indexing set. -/
theorem smallPlaces_classTorsionRank2_withoutResidueTwo :
    SelmerUnitClass.classTorsionRank2
      ((withoutResidueTwo Elkies28.LargeRamifiedFactorCover.smallPlaces).integer
        FactorField) =
    SelmerUnitClass.classTorsionRank2
      (Elkies28.LargeRamifiedFactorCover.smallPlaces.integer FactorField) := by
  rw [← smallBadPlaces_eq_smallPlaces]
  exact smallBadPlaces_classTorsionRank2_withoutResidueTwo

private lemma transported_ne {v w : HeightOneSpectrum (𝓞 K28Cubic.K)}
    (h : v ≠ w) : factorHeightOneSpectrumEquiv_K28.symm v ≠
      factorHeightOneSpectrumEquiv_K28.symm w :=
  factorHeightOneSpectrumEquiv_K28.symm.injective.ne h

private lemma transported_ne_of_prime_ne (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (v w : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hw : w.asIdeal.LiesOver (Ideal.span {(q : ℤ)})) (hpq : p ≠ q) :
    factorHeightOneSpectrumEquiv_K28.symm v ≠ factorHeightOneSpectrumEquiv_K28.symm w := by
  intro h
  have hu := congrArg (fun z : HeightOneSpectrum FactorIntegers => z.under (𝓞 ℚ)) h
  rw [transported_under_rationalPlace p hp v hv,
    transported_under_rationalPlace q hq w hw] at hu
  have hn := congrArg (fun z : HeightOneSpectrum (𝓞 ℚ) =>
    Rat.HeightOneSpectrum.natGenerator z) hu
  rw [natGenerator_rationalPlace, natGenerator_rationalPlace] at hn
  exact hpq hn

private lemma seven_vOne_ne_vTwo : Seven.vOne ≠ Seven.vTwo := by
  intro h
  exact Seven.primeOne_ideal_ne_primeTwo_ideal (congrArg HeightOneSpectrum.asIdeal h)

private lemma eleven_vOne_ne_vTwo : Eleven.vOne ≠ Eleven.vTwo := by
  intro h
  exact Eleven.primeOne_ideal_ne_primeTwo_ideal (congrArg HeightOneSpectrum.asIdeal h)

private lemma thirteen_vOne_ne_vTwo : Thirteen.vOne ≠ Thirteen.vTwo := by
  intro h
  exact Thirteen.primeOne_ideal_ne_primeTwo_ideal (congrArg HeightOneSpectrum.asIdeal h)

private lemma sevenVOne_notMem_residueTwo :
    sevenVOne ∉ ({sevenVTwo, elevenVTwo, thirteenVTwo} :
      Set (HeightOneSpectrum FactorIntegers)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  push_neg
  refine ⟨transported_ne seven_vOne_ne_vTwo, ?_, ?_⟩
  · exact transported_ne_of_prime_ne 7 11 (by norm_num) (by norm_num)
      Seven.vOne Eleven.vTwo Seven.primeOne.2.2 Eleven.primeTwo.2.2 (by norm_num)
  · exact transported_ne_of_prime_ne 7 13 (by norm_num) (by norm_num)
      Seven.vOne Thirteen.vTwo Seven.primeOne.2.2 Thirteen.primeTwo.2.2 (by norm_num)

private lemma elevenVOne_notMem_residueTwo :
    elevenVOne ∉ ({sevenVTwo, elevenVTwo, thirteenVTwo} :
      Set (HeightOneSpectrum FactorIntegers)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  push_neg
  refine ⟨?_, transported_ne eleven_vOne_ne_vTwo, ?_⟩
  · exact transported_ne_of_prime_ne 11 7 (by norm_num) (by norm_num)
      Eleven.vOne Seven.vTwo Eleven.primeOne.2.2 Seven.primeTwo.2.2 (by norm_num)
  · exact transported_ne_of_prime_ne 11 13 (by norm_num) (by norm_num)
      Eleven.vOne Thirteen.vTwo Eleven.primeOne.2.2 Thirteen.primeTwo.2.2 (by norm_num)

private lemma thirteenVOne_notMem_residueTwo :
    thirteenVOne ∉ ({sevenVTwo, elevenVTwo, thirteenVTwo} :
      Set (HeightOneSpectrum FactorIntegers)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  push_neg
  refine ⟨?_, ?_, transported_ne thirteen_vOne_ne_vTwo⟩
  · exact transported_ne_of_prime_ne 13 7 (by norm_num) (by norm_num)
      Thirteen.vOne Seven.vTwo Thirteen.primeOne.2.2 Seven.primeTwo.2.2 (by norm_num)
  · exact transported_ne_of_prime_ne 13 11 (by norm_num) (by norm_num)
      Thirteen.vOne Eleven.vTwo Thirteen.primeOne.2.2 Eleven.primeTwo.2.2 (by norm_num)

/-- Since all three degree-one partners are distinct from all three
residue-degree-two primes, the reinsert formulation is just set difference. -/
lemma withoutResidueTwo_eq_sdiff (U : Set (HeightOneSpectrum FactorIntegers))
    (h7 : sevenVOne ∈ U) (h11 : elevenVOne ∈ U) (h13 : thirteenVOne ∈ U) :
    withoutResidueTwo U = U \ {sevenVTwo, elevenVTwo, thirteenVTwo} := by
  have h7' : sevenVOne ∈ U \ {sevenVTwo, elevenVTwo, thirteenVTwo} :=
    ⟨h7, sevenVOne_notMem_residueTwo⟩
  have h11' : elevenVOne ∈ U \ {sevenVTwo, elevenVTwo, thirteenVTwo} :=
    ⟨h11, elevenVOne_notMem_residueTwo⟩
  have h13' : thirteenVOne ∈ U \ {sevenVTwo, elevenVTwo, thirteenVTwo} :=
    ⟨h13, thirteenVOne_notMem_residueTwo⟩
  simp only [withoutResidueTwo]
  rw [Set.insert_eq_of_mem h13', Set.insert_eq_of_mem h11', Set.insert_eq_of_mem h7']

/-- On D2's literal small set, the base is exactly the small set minus the three
residue-degree-two primes. -/
theorem withoutResidueTwo_smallPlaces :
    withoutResidueTwo Elkies28.LargeRamifiedFactorCover.smallPlaces =
      Elkies28.LargeRamifiedFactorCover.smallPlaces \
        {sevenVTwo, elevenVTwo, thirteenVTwo} := by
  apply withoutResidueTwo_eq_sdiff
  · rw [← smallBadPlaces_eq_smallPlaces]
    exact sevenVOne_mem_smallBadPlaces
  · rw [← smallBadPlaces_eq_smallPlaces]
    exact elevenVOne_mem_smallBadPlaces
  · rw [← smallBadPlaces_eq_smallPlaces]
    exact thirteenVOne_mem_smallBadPlaces

/-- The rank transport stated directly on the set difference corresponding to
the seventeen degree-one small-prime generators. -/
theorem smallPlaces_sdiff_classTorsionRank2 :
    SelmerUnitClass.classTorsionRank2
      ((Elkies28.LargeRamifiedFactorCover.smallPlaces \
        {sevenVTwo, elevenVTwo, thirteenVTwo}).integer FactorField) =
    SelmerUnitClass.classTorsionRank2
      (Elkies28.LargeRamifiedFactorCover.smallPlaces.integer FactorField) := by
  rw [← withoutResidueTwo_smallPlaces]
  exact smallPlaces_classTorsionRank2_withoutResidueTwo

#print sig Elkies28.K28SmallLocalization.withoutResidueTwo_smallPlaces
#print sig Elkies28.K28SmallLocalization.smallPlaces_sdiff_classTorsionRank2
#print axioms Elkies28.K28SmallLocalization.withoutResidueTwo_smallPlaces
#print axioms Elkies28.K28SmallLocalization.smallPlaces_sdiff_classTorsionRank2

/-- The literal full localization sets also agree. -/
theorem allBadPlaces_eq_fullPlaces :
    allBadPlaces = Elkies28.LargeRamifiedFactorCover.fullPlaces := rfl

end
end Elkies28.K28SmallLocalization

#print sig Elkies28.K28SmallLocalization.smallRationalPrimes_eq_smallRationalPlaces
#print sig Elkies28.K28SmallLocalization.smallBadPlaces_eq_smallPlaces
#print sig Elkies28.K28SmallLocalization.smallPlaces_classTorsionRank2_withoutResidueTwo
#print axioms Elkies28.K28SmallLocalization.smallRationalPrimes_eq_smallRationalPlaces
#print axioms Elkies28.K28SmallLocalization.smallBadPlaces_eq_smallPlaces
#print axioms Elkies28.K28SmallLocalization.smallPlaces_classTorsionRank2_withoutResidueTwo
