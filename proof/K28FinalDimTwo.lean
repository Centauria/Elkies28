import K28AllSmallSquares
import K28ActualEvenValuations
import FinalBits

/-! Unconditional K28 result: the two actual Kummer units give the independent
110/101 class characters, and hence the three large ramified classes have
F2-dimension exactly two.  All numerical inputs are proved in the imported
modules; none is a new hypothesis. -/

open scoped NumberField BigOperators Pointwise
open NumberField IsDedekindDomain

namespace Elkies28.K28Final

open Elkies28.K28ActualKummerCharacter Elkies28.K28ActualCharacterData
open Elkies28.K28KummerCertificates Elkies28.K28NormCert
open Elkies28.K28ActualFunctionals Elkies28.LargeRamifiedFactorCover
open Elkies28.LargeRamifiedDimTwo Elkies28.FactorRingTransport

noncomputable section

/-- Convert the integral local-square certificate to the unit-valued input of
`kummerFunctional`, using only the definitional unit/integral bridge. -/
theorem chi110_hsq : ∀ v ∈ smallKPlaces,
    IsSquare (algebraMap K28Cubic.K (New.LocField v) chi110Unit.val) := by
  intro v hv
  rw [chi110Unit_value, NumberField.RingOfIntegers.coe_eq_algebraMap]
  exact chi110_allSmallSquares v hv

theorem chi101_hsq : ∀ v ∈ smallKPlaces,
    IsSquare (algebraMap K28Cubic.K (New.LocField v) chi101Unit.val) := by
  intro v hv
  rw [chi101Unit_value, NumberField.RingOfIntegers.coe_eq_algebraMap]
  exact chi101_allSmallSquares v hv

/-- The first genuine localized class-character functional. -/
noncomputable def chi110_actualFunctional :
    LargeRamifiedDimTwo.ModTwoClassGroup →ₗ[ZMod 2] ZMod 2 :=
  chi110Functional chi110_even_off_small chi110_hsq

/-- The second genuine localized class-character functional. -/
noncomputable def chi101_actualFunctional :
    LargeRamifiedDimTwo.ModTwoClassGroup →ₗ[ZMod 2] ZMod 2 :=
  chi101Functional chi101_even_off_small chi101_hsq

/-- Actual evaluation of the first functional: 110 in the order (big,P1,P2). -/
theorem chi110_actual_eval (i : Fin 3) :
    chi110_actualFunctional (largeRamifiedClass i) = ![1, 0, 1] i := by
  have hc (j : Fin 3) : chi110_actualFunctional (largeRamifiedClass j) =
      largeRamifiedFrobeniusBits (factorCharacter chi110Unit chi110Unit_totallyPositive
        two_notMem_of_notMem_smallKPlaces chi110_even_off_small chi110_hsq) j := by
    rw [chi110_actualFunctional, chi110Functional_largeRamifiedClass]
    fin_cases j <;> rfl
  rw [hc i, largeRamifiedFrobeniusBits_chi110 chi110_even_off_small chi110_hsq]

/-- Actual evaluation of the second functional: 101 in the same order. -/
theorem chi101_actual_eval (i : Fin 3) :
    chi101_actualFunctional (largeRamifiedClass i) = ![1, 1, 0] i := by
  have hc (j : Fin 3) : chi101_actualFunctional (largeRamifiedClass j) =
      largeRamifiedFrobeniusBits (factorCharacter chi101Unit chi101Unit_totallyPositive
        two_notMem_of_notMem_smallKPlaces chi101_even_off_small chi101_hsq) j := by
    rw [chi101_actualFunctional, chi101Functional_largeRamifiedClass]
    fin_cases j <;> rfl
  rw [hc i, largeRamifiedFrobeniusBits_chi101 chi101_even_off_small chi101_hsq]

/-- The strict equality on the real K28 span, not a conditional upper bound. -/
theorem dimW_eq_two : Module.finrank (ZMod 2) largeRamifiedW = 2 := by
  exact finrank_largeRamifiedW_eq_two_of_kummer_certificates
    chi110_even_off_small chi110_hsq
    (largeRamifiedFrobeniusBits_chi110 chi110_even_off_small chi110_hsq)
    chi101_even_off_small chi101_hsq
    (largeRamifiedFrobeniusBits_chi101 chi101_even_off_small chi101_hsq)

#print sig chi110_hsq
#print sig chi101_hsq
#print sig chi110_actualFunctional
#print sig chi101_actualFunctional
#print sig chi110_actual_eval
#print sig chi101_actual_eval
#print sig dimW_eq_two
#print axioms chi110_hsq
#print axioms chi101_hsq
#print axioms chi110_actualFunctional
#print axioms chi101_actualFunctional
#print axioms chi110_actual_eval
#print axioms chi101_actual_eval
#print axioms dimW_eq_two

end
end Elkies28.K28Final
