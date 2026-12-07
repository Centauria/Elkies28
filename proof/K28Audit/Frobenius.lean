import FinalBits
import K28FinalDimTwo

/-!
# Audit pin: actual `110` and `101` Frobenius evaluations

The two characters are evaluated on the three *actual* large ramified prime
ideals of `K28Cubic.K`, in the order `(20650099, P1, P2)`.  The theorems below
instantiate the general Frobenius theorems with the real proved evenness and
local-square certificates, so no further hypothesis remains.
-/

open scoped NumberField BigOperators Pointwise
open IsDedekindDomain NumberField

noncomputable section

namespace K28Audit
namespace Frobenius

open Elkies28
open Elkies28.LargeRamifiedDimTwo Elkies28.K28ActualKummerCharacter
open Elkies28.K28ActualCharacterData Elkies28.LargeRamifiedFactorCover
open Elkies28.FactorRingTransport

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The actual `χ110` bits at `(20650099, P1, P2)` are `(1, 0, 1)`. -/
theorem actual_bits_chi110 :
    largeRamifiedFrobeniusBits
        (factorCharacter chi110Unit chi110Unit_totallyPositive
          two_notMem_of_notMem_smallKPlaces
          Elkies28.K28NormCert.chi110_even_off_small Elkies28.K28Final.chi110_hsq) =
      ![1, 0, 1] :=
  largeRamifiedFrobeniusBits_chi110 Elkies28.K28NormCert.chi110_even_off_small
    Elkies28.K28Final.chi110_hsq

/-- The actual `χ101` bits at `(20650099, P1, P2)` are `(1, 1, 0)`. -/
theorem actual_bits_chi101 :
    largeRamifiedFrobeniusBits
        (factorCharacter chi101Unit chi101Unit_totallyPositive
          two_notMem_of_notMem_smallKPlaces
          Elkies28.K28NormCert.chi101_even_off_small Elkies28.K28Final.chi101_hsq) =
      ![1, 1, 0] :=
  largeRamifiedFrobeniusBits_chi101 Elkies28.K28NormCert.chi101_even_off_small
    Elkies28.K28Final.chi101_hsq

/-- Over `F₂` two rows are linearly dependent exactly when they are equal; the
two actual evaluation rows differ, so they are independent. -/
theorem rows_independent :
    (![1, 0, 1] : Fin 3 → ZMod 2) ≠ ![1, 1, 0] := by
  intro h
  have := congrFun h 1
  exact absurd this (by decide)

#print sig actual_bits_chi110
#print sig actual_bits_chi101
#print sig rows_independent
#print sig largeRamifiedFrobeniusBits
#print sig factorCharacter

end Frobenius
end K28Audit
