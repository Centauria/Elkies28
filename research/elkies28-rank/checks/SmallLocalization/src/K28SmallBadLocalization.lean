import K28SmallPlaces

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28SmallLocalization

noncomputable section

open scoped Classical
open Elkies28.FactorRingTransport
open Elkies28.K28SmallResidueTwo
open Elkies28.K28SmallResidueTwo.Factor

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

/-- The nine small rational primes occurring in the restricted relation-matrix
localization. -/
def smallRationalPrimes : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | Rat.HeightOneSpectrum.natGenerator v = 2 ∨
    Rat.HeightOneSpectrum.natGenerator v = 3 ∨
    Rat.HeightOneSpectrum.natGenerator v = 5 ∨
    Rat.HeightOneSpectrum.natGenerator v = 7 ∨
    Rat.HeightOneSpectrum.natGenerator v = 11 ∨
    Rat.HeightOneSpectrum.natGenerator v = 13 ∨
    Rat.HeightOneSpectrum.natGenerator v = 17 ∨
    Rat.HeightOneSpectrum.natGenerator v = 19 ∨
    Rat.HeightOneSpectrum.natGenerator v = 48463}

/-- The genuine fibre set above the nine small rational primes. -/
abbrev smallBadPlaces : Set (HeightOneSpectrum FactorIntegers) :=
  Elkies28.NormalFactor.FactorPrimesAbove ElkiesDescent.e28Normal
    smallRationalPrimes Elkies28.E28Norm.e28Factor

lemma transported_mem_smallBadPlaces (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hs : rationalPlace p hp ∈ smallRationalPrimes) :
    factorHeightOneSpectrumEquiv_K28.symm v ∈ smallBadPlaces := by
  apply (HeightOneSpectrum.mem_primesAbove_iff (𝓞 ℚ) FactorIntegers
    smallRationalPrimes (factorHeightOneSpectrumEquiv_K28.symm v)).mpr
  rw [transported_under_rationalPlace p hp v hv]
  exact hs

private lemma seven_small : rationalPlace 7 (by norm_num) ∈ smallRationalPrimes := by
  simp [smallRationalPrimes, natGenerator_rationalPlace]

private lemma eleven_small : rationalPlace 11 (by norm_num) ∈ smallRationalPrimes := by
  simp [smallRationalPrimes, natGenerator_rationalPlace]

private lemma thirteen_small : rationalPlace 13 (by norm_num) ∈ smallRationalPrimes := by
  simp [smallRationalPrimes, natGenerator_rationalPlace]

/-- The six explicit primes belong to the small-bad-prime fibre set. -/
theorem sevenVOne_mem_smallBadPlaces : sevenVOne ∈ smallBadPlaces :=
  transported_mem_smallBadPlaces 7 (by norm_num) Seven.vOne Seven.primeOne.2.2 seven_small

theorem sevenVTwo_mem_smallBadPlaces : sevenVTwo ∈ smallBadPlaces :=
  transported_mem_smallBadPlaces 7 (by norm_num) Seven.vTwo Seven.primeTwo.2.2 seven_small

theorem elevenVOne_mem_smallBadPlaces : elevenVOne ∈ smallBadPlaces :=
  transported_mem_smallBadPlaces 11 (by norm_num) Eleven.vOne Eleven.primeOne.2.2 eleven_small

theorem elevenVTwo_mem_smallBadPlaces : elevenVTwo ∈ smallBadPlaces :=
  transported_mem_smallBadPlaces 11 (by norm_num) Eleven.vTwo Eleven.primeTwo.2.2 eleven_small

theorem thirteenVOne_mem_smallBadPlaces : thirteenVOne ∈ smallBadPlaces :=
  transported_mem_smallBadPlaces 13 (by norm_num) Thirteen.vOne Thirteen.primeOne.2.2 thirteen_small

theorem thirteenVTwo_mem_smallBadPlaces : thirteenVTwo ∈ smallBadPlaces :=
  transported_mem_smallBadPlaces 13 (by norm_num) Thirteen.vTwo Thirteen.primeTwo.2.2 thirteen_small

/-- Remove the three residue-degree-two primes from `U`, then explicitly
reinsert their degree-one partners.  The latter insertion makes membership
hypotheses unnecessary even if another prime has not yet been compared. -/
def withoutResidueTwo (U : Set (HeightOneSpectrum FactorIntegers)) :
    Set (HeightOneSpectrum FactorIntegers) :=
  insert sevenVOne (insert elevenVOne (insert thirteenVOne
    (U \ {sevenVTwo, elevenVTwo, thirteenVTwo})))

lemma insert_residueTwo_without (U : Set (HeightOneSpectrum FactorIntegers))
    (h7one : sevenVOne ∈ U) (h11one : elevenVOne ∈ U) (h13one : thirteenVOne ∈ U)
    (h7 : sevenVTwo ∈ U) (h11 : elevenVTwo ∈ U) (h13 : thirteenVTwo ∈ U) :
    insert thirteenVTwo (insert elevenVTwo (insert sevenVTwo
      (withoutResidueTwo U))) = U := by
  ext v
  constructor
  · intro hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | hv
    · exact h13
    rcases hv with rfl | hv
    · exact h11
    rcases hv with rfl | hv
    · exact h7
    simp only [withoutResidueTwo, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff] at hv
    rcases hv with rfl | hv
    · exact h7one
    rcases hv with rfl | hv
    · exact h11one
    rcases hv with rfl | hv
    · exact h13one
    exact hv.1
  · intro hv
    by_cases htwo : v ∈ ({sevenVTwo, elevenVTwo, thirteenVTwo} :
        Set (HeightOneSpectrum FactorIntegers))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at htwo ⊢
      rcases htwo with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · have hbase : v ∈ withoutResidueTwo U := by
        simp only [withoutResidueTwo, Set.mem_insert_iff, Set.mem_sdiff]
        exact Or.inr (Or.inr (Or.inr ⟨hv, htwo⟩))
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ hbase))

/-- Adjoining the three residue-degree-two primes to any set already containing
their degree-one partners leaves the actual class group unchanged. -/
noncomputable def withoutResidueTwoClassGroupEquiv
    (U : Set (HeightOneSpectrum FactorIntegers))
    (h7one : sevenVOne ∈ U) (h11one : elevenVOne ∈ U) (h13one : thirteenVOne ∈ U)
    (h7 : sevenVTwo ∈ U) (h11 : elevenVTwo ∈ U) (h13 : thirteenVTwo ∈ U) :
    ClassGroup ((withoutResidueTwo U).integer FactorField) ≃*
      ClassGroup ((insert thirteenVTwo (insert elevenVTwo (insert sevenVTwo
        (withoutResidueTwo U)))).integer FactorField) := by
  let e₇ := redundantPrimeClassGroupEquiv FactorField (withoutResidueTwo U)
    sevenVOne sevenVTwo (by simp [withoutResidueTwo]) factor_seven_classGroup_relation
  let e₁₁ := redundantPrimeClassGroupEquiv FactorField
    (insert sevenVTwo (withoutResidueTwo U)) elevenVOne elevenVTwo
    (by simp [withoutResidueTwo]) factor_eleven_classGroup_relation
  let e₁₃ := redundantPrimeClassGroupEquiv FactorField
    (insert elevenVTwo (insert sevenVTwo (withoutResidueTwo U)))
    thirteenVOne thirteenVTwo (by simp [withoutResidueTwo]) factor_thirteen_classGroup_relation
  exact (e₇.trans e₁₁).trans e₁₃

/-- Rank transport for an arbitrary genuine fibre set containing the six
primes, provided separately for each instantiation below. -/
theorem classTorsionRank2_withoutResidueTwo
    (U : Set (HeightOneSpectrum FactorIntegers))
    (h7one : sevenVOne ∈ U) (h11one : elevenVOne ∈ U) (h13one : thirteenVOne ∈ U)
    (h7 : sevenVTwo ∈ U) (h11 : elevenVTwo ∈ U) (h13 : thirteenVTwo ∈ U) :
    SelmerUnitClass.classTorsionRank2 ((withoutResidueTwo U).integer FactorField) =
      SelmerUnitClass.classTorsionRank2 (U.integer FactorField) := by
  letI : Finite (ClassGroup FactorIntegers) :=
    NumberField.finite_classGroup_integralClosure ℚ FactorField
  have h := twoRank_eq_of_addEquiv
    (withoutResidueTwoClassGroupEquiv U h7one h11one h13one h7 h11 h13).toAdditive
  rw [FactorRingTransport.classTorsionRank2_eq_twoRank,
    FactorRingTransport.classTorsionRank2_eq_twoRank]
  exact h.trans (congrArg (fun V : Set (HeightOneSpectrum FactorIntegers) =>
    Elkies28.ClassCount.twoRank (Additive (ClassGroup (V.integer FactorField))))
    (insert_residueTwo_without U h7one h11one h13one h7 h11 h13))

/-- The actual small-bad-prime localized two-rank is unchanged by deleting the
three residue-degree-two places while retaining their degree-one partners. -/
theorem smallBadPlaces_classTorsionRank2_withoutResidueTwo :
    SelmerUnitClass.classTorsionRank2
      ((withoutResidueTwo smallBadPlaces).integer FactorField) =
    SelmerUnitClass.classTorsionRank2 (smallBadPlaces.integer FactorField) :=
  classTorsionRank2_withoutResidueTwo smallBadPlaces
    sevenVOne_mem_smallBadPlaces elevenVOne_mem_smallBadPlaces thirteenVOne_mem_smallBadPlaces
    sevenVTwo_mem_smallBadPlaces elevenVTwo_mem_smallBadPlaces thirteenVTwo_mem_smallBadPlaces

/-- The same transport on the literal complete bad-place set of the final
Selmer target. -/
theorem allBadPlaces_classTorsionRank2_withoutResidueTwo :
    SelmerUnitClass.classTorsionRank2
      ((withoutResidueTwo allBadPlaces).integer FactorField) =
    SelmerUnitClass.classTorsionRank2 (allBadPlaces.integer FactorField) :=
  classTorsionRank2_withoutResidueTwo allBadPlaces
    sevenVOne_mem_allBadPlaces elevenVOne_mem_allBadPlaces thirteenVOne_mem_allBadPlaces
    sevenVTwo_mem_allBadPlaces elevenVTwo_mem_allBadPlaces thirteenVTwo_mem_allBadPlaces

end
end Elkies28.K28SmallLocalization

#print sig Elkies28.K28SmallLocalization.smallBadPlaces_classTorsionRank2_withoutResidueTwo
#print sig Elkies28.K28SmallLocalization.allBadPlaces_classTorsionRank2_withoutResidueTwo
#print axioms Elkies28.K28SmallLocalization.withoutResidueTwoClassGroupEquiv
#print axioms Elkies28.K28SmallLocalization.classTorsionRank2_withoutResidueTwo
#print axioms Elkies28.K28SmallLocalization.smallBadPlaces_classTorsionRank2_withoutResidueTwo
#print axioms Elkies28.K28SmallLocalization.allBadPlaces_classTorsionRank2_withoutResidueTwo
