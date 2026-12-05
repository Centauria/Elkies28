import K28SmallS0Bridge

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

/-- The inclusion-induced extension is the ordinary `ClassGroup.extendedHom`.
In particular its composition with extension from the base ring is extension
from the base ring, on every actual ideal class (not merely on two-ranks). -/
theorem integerExtension_comp_extendedHom
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {S₀ S : Set (HeightOneSpectrum R)} (h : S₀ ⊆ S) :
    (integerExtension K h).comp (ClassGroup.extendedHom R (S₀.integer K)) =
      ClassGroup.extendedHom R (S.integer K) := by
  letI : Algebra (S₀.integer K) (S.integer K) :=
    (integerInclusion K h).toRingHom.toAlgebra
  letI : FaithfulSMul (S₀.integer K) (S.integer K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (integerInclusion_injective K h)
  letI : IsScalarTower R (S₀.integer K) (S.integer K) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (integerInclusion K h).commutes r |>.symm
  letI : Module.IsTorsionFree (S₀.integer K) (S.integer K) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (integerInclusion_injective K h)
  letI : Module.IsTorsionFree R (S.integer K) :=
    Module.IsTorsionFree.trans_faithfulSMul R (S₀.integer K) (S.integer K)
  exact ClassGroup.extendedHom_comp R (S₀.integer K) (S.integer K)

/-- Pointwise form of the preceding localization square. -/
theorem integerExtension_extendedHom
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {S₀ S : Set (HeightOneSpectrum R)} (h : S₀ ⊆ S)
    (x : ClassGroup R) :
    integerExtension K h (ClassGroup.extendedHom R (S₀.integer K) x) =
      ClassGroup.extendedHom R (S.integer K) x := by
  exact DFunLike.congr_fun (integerExtension_comp_extendedHom K h) x

/-- Extension of classes is compatible with transporting a localized ring
along an equality of its defining set of places. -/
theorem extendedHom_cast_of_set_eq
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {U V : Set (HeightOneSpectrum R)} (h : U = V) (x : ClassGroup R) :
    h ▸ ClassGroup.extendedHom R (U.integer K) x =
      ClassGroup.extendedHom R (V.integer K) x := by
  subst V
  rfl

/-- The equivalence obtained by adjoining a redundant prime is definitionally
the inclusion-induced map.  Thus it transports every extended ideal class to
the same extended ideal class. -/
theorem redundantPrimeClassGroupEquiv_extendedHom
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (T : Set (HeightOneSpectrum R)) (v₁ v₂ : HeightOneSpectrum R)
    (hv₁ : v₁ ∈ T) (hrel : v₁.classGroupMk * v₂.classGroupMk = 1)
    (x : ClassGroup R) :
    redundantPrimeClassGroupEquiv K T v₁ v₂ hv₁ hrel
        (ClassGroup.extendedHom R (T.integer K) x) =
      ClassGroup.extendedHom R ((insert v₂ T).integer K) x := by
  exact integerExtension_extendedHom K (Set.subset_insert v₂ T) x

/-- Class-level compatibility for the actual K28 degree-one-three/six
localization equivalence.  This is the operation missing from a statement only
about equality of two-ranks. -/
theorem smallResidueSixClassGroupEquiv_extendedHom
    (x : ClassGroup FactorIntegers) :
    smallResidueSixClassGroupEquiv
        (ClassGroup.extendedHom FactorIntegers (degreeOneThree.integer FactorField) x) =
      ClassGroup.extendedHom FactorIntegers (smallResidueSix.integer FactorField) x := by
  have h7mem : sevenVOne ∈ degreeOneThree := by simp [degreeOneThree]
  have h11mem : elevenVOne ∈ insert sevenVTwo degreeOneThree := by simp [degreeOneThree]
  have h13mem : thirteenVOne ∈ insert elevenVTwo (insert sevenVTwo degreeOneThree) := by
    simp [degreeOneThree]
  let e₇ := redundantPrimeClassGroupEquiv FactorField degreeOneThree
    sevenVOne sevenVTwo h7mem factor_seven_classGroup_relation
  let e₁₁ := redundantPrimeClassGroupEquiv FactorField (insert sevenVTwo degreeOneThree)
    elevenVOne elevenVTwo h11mem factor_eleven_classGroup_relation
  let e₁₃ := redundantPrimeClassGroupEquiv FactorField
    (insert elevenVTwo (insert sevenVTwo degreeOneThree))
    thirteenVOne thirteenVTwo h13mem factor_thirteen_classGroup_relation
  change e₁₃ (e₁₁ (e₇
    (ClassGroup.extendedHom FactorIntegers (degreeOneThree.integer FactorField) x))) = _
  have h7step : e₇
      (ClassGroup.extendedHom FactorIntegers (degreeOneThree.integer FactorField) x) =
      ClassGroup.extendedHom FactorIntegers ((insert sevenVTwo degreeOneThree).integer FactorField) x :=
    redundantPrimeClassGroupEquiv_extendedHom FactorField degreeOneThree
      sevenVOne sevenVTwo h7mem factor_seven_classGroup_relation x
  have h11step : e₁₁
      (ClassGroup.extendedHom FactorIntegers ((insert sevenVTwo degreeOneThree).integer FactorField) x) =
      ClassGroup.extendedHom FactorIntegers
        ((insert elevenVTwo (insert sevenVTwo degreeOneThree)).integer FactorField) x :=
    redundantPrimeClassGroupEquiv_extendedHom FactorField (insert sevenVTwo degreeOneThree)
      elevenVOne elevenVTwo h11mem factor_eleven_classGroup_relation x
  have h13step : e₁₃
      (ClassGroup.extendedHom FactorIntegers
        ((insert elevenVTwo (insert sevenVTwo degreeOneThree)).integer FactorField) x) = _ :=
    redundantPrimeClassGroupEquiv_extendedHom FactorField
      (insert elevenVTwo (insert sevenVTwo degreeOneThree))
      thirteenVOne thirteenVTwo h13mem factor_thirteen_classGroup_relation x
  calc
    _ = e₁₃ (e₁₁ (ClassGroup.extendedHom FactorIntegers
        ((insert sevenVTwo degreeOneThree).integer FactorField) x)) :=
      congrArg (fun y ↦ e₁₃ (e₁₁ y)) h7step
    _ = e₁₃ (ClassGroup.extendedHom FactorIntegers
        ((insert elevenVTwo (insert sevenVTwo degreeOneThree)).integer FactorField) x) :=
      congrArg (fun y ↦ e₁₃ y) h11step
    _ = _ := h13step

/-- Homomorphism form of the K28 class-level compatibility square. -/
theorem smallResidueSixClassGroupEquiv_comp_extendedHom :
    smallResidueSixClassGroupEquiv.toMonoidHom.comp
        (ClassGroup.extendedHom FactorIntegers (degreeOneThree.integer FactorField)) =
      ClassGroup.extendedHom FactorIntegers (smallResidueSix.integer FactorField) := by
  ext x
  exact smallResidueSixClassGroupEquiv_extendedHom x

/-- The general deletion/reinsertion equivalence also respects actual extended
classes, before using the set equality which identifies the reinserted set. -/
theorem withoutResidueTwoClassGroupEquiv_extendedHom
    (U : Set (HeightOneSpectrum FactorIntegers))
    (h7one : sevenVOne ∈ U) (h11one : elevenVOne ∈ U) (h13one : thirteenVOne ∈ U)
    (h7 : sevenVTwo ∈ U) (h11 : elevenVTwo ∈ U) (h13 : thirteenVTwo ∈ U)
    (x : ClassGroup FactorIntegers) :
    withoutResidueTwoClassGroupEquiv U h7one h11one h13one h7 h11 h13
        (ClassGroup.extendedHom FactorIntegers ((withoutResidueTwo U).integer FactorField) x) =
      ClassGroup.extendedHom FactorIntegers
        ((insert thirteenVTwo (insert elevenVTwo (insert sevenVTwo
          (withoutResidueTwo U)))).integer FactorField) x := by
  have h7mem : sevenVOne ∈ withoutResidueTwo U := by simp [withoutResidueTwo]
  have h11mem : elevenVOne ∈ insert sevenVTwo (withoutResidueTwo U) := by
    simp [withoutResidueTwo]
  have h13mem : thirteenVOne ∈ insert elevenVTwo (insert sevenVTwo (withoutResidueTwo U)) := by
    simp [withoutResidueTwo]
  let e₇ := redundantPrimeClassGroupEquiv FactorField (withoutResidueTwo U)
    sevenVOne sevenVTwo h7mem factor_seven_classGroup_relation
  let e₁₁ := redundantPrimeClassGroupEquiv FactorField
    (insert sevenVTwo (withoutResidueTwo U)) elevenVOne elevenVTwo h11mem
    factor_eleven_classGroup_relation
  let e₁₃ := redundantPrimeClassGroupEquiv FactorField
    (insert elevenVTwo (insert sevenVTwo (withoutResidueTwo U)))
    thirteenVOne thirteenVTwo h13mem factor_thirteen_classGroup_relation
  change e₁₃ (e₁₁ (e₇
    (ClassGroup.extendedHom FactorIntegers ((withoutResidueTwo U).integer FactorField) x))) = _
  have h7step : e₇
      (ClassGroup.extendedHom FactorIntegers ((withoutResidueTwo U).integer FactorField) x) =
      ClassGroup.extendedHom FactorIntegers
        ((insert sevenVTwo (withoutResidueTwo U)).integer FactorField) x :=
    redundantPrimeClassGroupEquiv_extendedHom FactorField (withoutResidueTwo U)
      sevenVOne sevenVTwo h7mem factor_seven_classGroup_relation x
  have h11step : e₁₁
      (ClassGroup.extendedHom FactorIntegers
        ((insert sevenVTwo (withoutResidueTwo U)).integer FactorField) x) =
      ClassGroup.extendedHom FactorIntegers
        ((insert elevenVTwo (insert sevenVTwo (withoutResidueTwo U))).integer FactorField) x :=
    redundantPrimeClassGroupEquiv_extendedHom FactorField (insert sevenVTwo (withoutResidueTwo U))
      elevenVOne elevenVTwo h11mem factor_eleven_classGroup_relation x
  have h13step : e₁₃
      (ClassGroup.extendedHom FactorIntegers
        ((insert elevenVTwo (insert sevenVTwo (withoutResidueTwo U))).integer FactorField) x) = _ :=
    redundantPrimeClassGroupEquiv_extendedHom FactorField
      (insert elevenVTwo (insert sevenVTwo (withoutResidueTwo U)))
      thirteenVOne thirteenVTwo h13mem factor_thirteen_classGroup_relation x
  calc
    _ = e₁₃ (e₁₁ (ClassGroup.extendedHom FactorIntegers
        ((insert sevenVTwo (withoutResidueTwo U)).integer FactorField) x)) :=
      congrArg (fun y ↦ e₁₃ (e₁₁ y)) h7step
    _ = e₁₃ (ClassGroup.extendedHom FactorIntegers
        ((insert elevenVTwo (insert sevenVTwo (withoutResidueTwo U))).integer FactorField) x) :=
      congrArg (fun y ↦ e₁₃ y) h11step
    _ = _ := h13step

/-- After the proved reinsert/set equality, the deletion equivalence sends
extended classes to extended classes in the original localized ring `U`. -/
theorem withoutResidueTwoClassGroupEquiv_extendedHom_original
    (U : Set (HeightOneSpectrum FactorIntegers))
    (h7one : sevenVOne ∈ U) (h11one : elevenVOne ∈ U) (h13one : thirteenVOne ∈ U)
    (h7 : sevenVTwo ∈ U) (h11 : elevenVTwo ∈ U) (h13 : thirteenVTwo ∈ U)
    (x : ClassGroup FactorIntegers) :
    (insert_residueTwo_without U h7one h11one h13one h7 h11 h13) ▸
        withoutResidueTwoClassGroupEquiv U h7one h11one h13one h7 h11 h13
          (ClassGroup.extendedHom FactorIntegers
            ((withoutResidueTwo U).integer FactorField) x) =
      ClassGroup.extendedHom FactorIntegers (U.integer FactorField) x := by
  let hset := insert_residueTwo_without U h7one h11one h13one h7 h11 h13
  change hset ▸ withoutResidueTwoClassGroupEquiv U h7one h11one h13one h7 h11 h13
    (ClassGroup.extendedHom FactorIntegers ((withoutResidueTwo U).integer FactorField) x) = _
  calc
    _ = hset ▸ ClassGroup.extendedHom FactorIntegers
        ((insert thirteenVTwo (insert elevenVTwo (insert sevenVTwo
          (withoutResidueTwo U)))).integer FactorField) x :=
      congrArg (fun y ↦ hset ▸ y)
        (withoutResidueTwoClassGroupEquiv_extendedHom U h7one h11one h13one h7 h11 h13 x)
    _ = _ := extendedHom_cast_of_set_eq FactorField hset x

/-- Literal small-bad-place instantiation of the class-level transport, with
the original normalized-factor integers and all six membership proofs. -/
theorem smallBadPlaces_withoutResidueTwoClassGroupEquiv_extendedHom
    (x : ClassGroup FactorIntegers) :
    withoutResidueTwoClassGroupEquiv smallBadPlaces
        sevenVOne_mem_smallBadPlaces elevenVOne_mem_smallBadPlaces
        thirteenVOne_mem_smallBadPlaces sevenVTwo_mem_smallBadPlaces
        elevenVTwo_mem_smallBadPlaces thirteenVTwo_mem_smallBadPlaces
        (ClassGroup.extendedHom FactorIntegers
          ((withoutResidueTwo smallBadPlaces).integer FactorField) x) =
      ClassGroup.extendedHom FactorIntegers
        ((insert thirteenVTwo (insert elevenVTwo (insert sevenVTwo
          (withoutResidueTwo smallBadPlaces)))).integer FactorField) x := by
  exact withoutResidueTwoClassGroupEquiv_extendedHom smallBadPlaces
    sevenVOne_mem_smallBadPlaces elevenVOne_mem_smallBadPlaces
    thirteenVOne_mem_smallBadPlaces sevenVTwo_mem_smallBadPlaces
    elevenVTwo_mem_smallBadPlaces thirteenVTwo_mem_smallBadPlaces x

/-- The original-ring form on the literal normalized-factor small-bad fibre. -/
theorem smallBadPlaces_withoutResidueTwoClassGroupEquiv_extendedHom_original
    (x : ClassGroup FactorIntegers) :
    (insert_residueTwo_without smallBadPlaces
      sevenVOne_mem_smallBadPlaces elevenVOne_mem_smallBadPlaces
      thirteenVOne_mem_smallBadPlaces sevenVTwo_mem_smallBadPlaces
      elevenVTwo_mem_smallBadPlaces thirteenVTwo_mem_smallBadPlaces) ▸
        withoutResidueTwoClassGroupEquiv smallBadPlaces
          sevenVOne_mem_smallBadPlaces elevenVOne_mem_smallBadPlaces
          thirteenVOne_mem_smallBadPlaces sevenVTwo_mem_smallBadPlaces
          elevenVTwo_mem_smallBadPlaces thirteenVTwo_mem_smallBadPlaces
          (ClassGroup.extendedHom FactorIntegers
            ((withoutResidueTwo smallBadPlaces).integer FactorField) x) =
      ClassGroup.extendedHom FactorIntegers (smallBadPlaces.integer FactorField) x := by
  exact withoutResidueTwoClassGroupEquiv_extendedHom_original smallBadPlaces
    sevenVOne_mem_smallBadPlaces elevenVOne_mem_smallBadPlaces
    thirteenVOne_mem_smallBadPlaces sevenVTwo_mem_smallBadPlaces
    elevenVTwo_mem_smallBadPlaces thirteenVTwo_mem_smallBadPlaces x

end
end Elkies28.K28SmallLocalization

#print sig Elkies28.K28SmallLocalization.integerExtension_comp_extendedHom
#print sig Elkies28.K28SmallLocalization.integerExtension_extendedHom
#print sig Elkies28.K28SmallLocalization.extendedHom_cast_of_set_eq
#print sig Elkies28.K28SmallLocalization.redundantPrimeClassGroupEquiv_extendedHom
#print sig Elkies28.K28SmallLocalization.smallResidueSixClassGroupEquiv_extendedHom
#print sig Elkies28.K28SmallLocalization.smallResidueSixClassGroupEquiv_comp_extendedHom
#print sig Elkies28.K28SmallLocalization.withoutResidueTwoClassGroupEquiv_extendedHom
#print sig Elkies28.K28SmallLocalization.withoutResidueTwoClassGroupEquiv_extendedHom_original
#print sig Elkies28.K28SmallLocalization.smallBadPlaces_withoutResidueTwoClassGroupEquiv_extendedHom
#print sig Elkies28.K28SmallLocalization.smallBadPlaces_withoutResidueTwoClassGroupEquiv_extendedHom_original
#print axioms Elkies28.K28SmallLocalization.integerExtension_comp_extendedHom
#print axioms Elkies28.K28SmallLocalization.integerExtension_extendedHom
#print axioms Elkies28.K28SmallLocalization.extendedHom_cast_of_set_eq
#print axioms Elkies28.K28SmallLocalization.redundantPrimeClassGroupEquiv_extendedHom
#print axioms Elkies28.K28SmallLocalization.smallResidueSixClassGroupEquiv_extendedHom
#print axioms Elkies28.K28SmallLocalization.smallResidueSixClassGroupEquiv_comp_extendedHom
#print axioms Elkies28.K28SmallLocalization.withoutResidueTwoClassGroupEquiv_extendedHom
#print axioms Elkies28.K28SmallLocalization.withoutResidueTwoClassGroupEquiv_extendedHom_original
#print axioms Elkies28.K28SmallLocalization.smallBadPlaces_withoutResidueTwoClassGroupEquiv_extendedHom
#print axioms Elkies28.K28SmallLocalization.smallBadPlaces_withoutResidueTwoClassGroupEquiv_extendedHom_original
