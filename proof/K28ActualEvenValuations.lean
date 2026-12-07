import K28NormParitySmallSupport
import K28ActualCharacterData
import K28NormCertTree110Root
import K28NormCertTree101Root

open NumberField IsDedekindDomain
namespace Elkies28.K28NormCert
open K28NormParity K28ActualKummerCharacter K28ActualCharacterData

/-- The row norm pairing certificate supplies every non-retained valuation
of the first actual localized Kummer generator. -/
theorem chi110_even_off_small (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∉ smallKPlaces) :
    Even ((v.valuation K28Cubic.K) chi110Unit.val).log := by
  have h := even_valuation_off_small_of_checked_rows Tree110.rows
    Tree110.rows_checked Tree110.weight_zero v hv
  simpa only [K28ActualCharacterData.chi110Unit_value,
    K28KummerWitnessData.chi110_integral, Tree110.rows_exact] using h

/-- The row norm pairing certificate supplies every non-retained valuation
of the second actual localized Kummer generator. -/
theorem chi101_even_off_small (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∉ smallKPlaces) :
    Even ((v.valuation K28Cubic.K) chi101Unit.val).log := by
  have h := even_valuation_off_small_of_checked_rows Tree101.rows
    Tree101.rows_checked Tree101.weight_zero v hv
  simpa only [K28ActualCharacterData.chi101Unit_value,
    K28KummerWitnessData.chi101_integral, Tree101.rows_exact] using h

#print sig chi110_even_off_small
#print axioms chi110_even_off_small
#print sig chi101_even_off_small
#print axioms chi101_even_off_small
end Elkies28.K28NormCert
