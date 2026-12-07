import K28ActualEvenValuations
import K28AllSmallSquares
import K28FinalDimTwo

/-!
# Audit pin: the real inputs actually proved for the two Kummer witnesses

This file contains no new hypothesis: every item is re-exported at its fully
expanded type from the proof sources, so that a consumer can check each input of
the two class characters separately:

* the two integral Kummer elements are nonzero and totally positive;
* their non-retained (non-small) valuations are all even;
* their retained small-prime places are all local squares;
* consequently the local-square hypothesis `hsq` used for the localized
  class-character descent holds for the actual units.
-/

open scoped NumberField BigOperators Pointwise
open NumberField IsDedekindDomain

namespace K28Audit
namespace CharacterInputs

open Elkies28
open Elkies28.K28ActualKummerCharacter

/-- The first recovered integral Kummer element is nonzero. -/
theorem chi110_integral_ne_zero :
    Elkies28.K28KummerWitnessData.chi110_integral ≠ 0 :=
  Elkies28.K28KummerWitnessData.chi110_integral_ne_zero

/-- The second recovered integral Kummer element is nonzero. -/
theorem chi101_integral_ne_zero :
    Elkies28.K28KummerWitnessData.chi101_integral ≠ 0 :=
  Elkies28.K28KummerWitnessData.chi101_integral_ne_zero

/-- The first actual unit is the image of the integral witness. -/
theorem chi110Unit_value :
    Elkies28.K28ActualCharacterData.chi110Unit.val =
      (Elkies28.K28KummerWitnessData.chi110_integral : K28Cubic.K) :=
  Elkies28.K28ActualCharacterData.chi110Unit_value

/-- The second actual unit is the image of the integral witness. -/
theorem chi101Unit_value :
    Elkies28.K28ActualCharacterData.chi101Unit.val =
      (Elkies28.K28KummerWitnessData.chi101_integral : K28Cubic.K) :=
  Elkies28.K28ActualCharacterData.chi101Unit_value

/-- The first witness is totally positive (needed for the Kummer functional). -/
theorem chi110Unit_totallyPositive :
    New.IsTotallyPositive Elkies28.K28ActualCharacterData.chi110Unit.val :=
  Elkies28.K28ActualCharacterData.chi110Unit_totallyPositive

/-- The second witness is totally positive. -/
theorem chi101Unit_totallyPositive :
    New.IsTotallyPositive Elkies28.K28ActualCharacterData.chi101Unit.val :=
  Elkies28.K28ActualCharacterData.chi101Unit_totallyPositive

/-- Every non-retained place of the first witness has even valuation. -/
theorem chi110_even_off_small (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∉ smallKPlaces) :
    Even ((v.valuation K28Cubic.K) Elkies28.K28ActualCharacterData.chi110Unit.val).log :=
  Elkies28.K28NormCert.chi110_even_off_small v hv

/-- Every non-retained place of the second witness has even valuation. -/
theorem chi101_even_off_small (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∉ smallKPlaces) :
    Even ((v.valuation K28Cubic.K) Elkies28.K28ActualCharacterData.chi101Unit.val).log :=
  Elkies28.K28NormCert.chi101_even_off_small v hv

/-- The first integral witness is a local square at every retained small place. -/
theorem chi110_allSmallSquares :
    Elkies28.K28KummerCertificates.allSmallSquares
      Elkies28.K28KummerWitnessData.chi110_integral :=
  Elkies28.K28KummerCertificates.chi110_allSmallSquares

/-- The second integral witness is a local square at every retained small place. -/
theorem chi101_allSmallSquares :
    Elkies28.K28KummerCertificates.allSmallSquares
      Elkies28.K28KummerWitnessData.chi101_integral :=
  Elkies28.K28KummerCertificates.chi101_allSmallSquares

/-- The local-square input of the first localized class character, for the
actual first Kummer unit. -/
theorem chi110_hsq : ∀ v ∈ smallKPlaces,
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      Elkies28.K28ActualCharacterData.chi110Unit.val) :=
  Elkies28.K28Final.chi110_hsq

/-- The local-square input of the second localized class character. -/
theorem chi101_hsq : ∀ v ∈ smallKPlaces,
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      Elkies28.K28ActualCharacterData.chi101Unit.val) :=
  Elkies28.K28Final.chi101_hsq

#print sig chi110_integral_ne_zero
#print sig chi101_integral_ne_zero
#print sig chi110Unit_value
#print sig chi101Unit_value
#print sig chi110Unit_totallyPositive
#print sig chi101Unit_totallyPositive
#print sig chi110_even_off_small
#print sig chi101_even_off_small
#print sig chi110_allSmallSquares
#print sig chi101_allSmallSquares
#print sig chi110_hsq
#print sig chi101_hsq

end CharacterInputs
end K28Audit
