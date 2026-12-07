import K28All48463Certificate
import K28SmallSquareCertificates

namespace Elkies28.K28KummerCertificates

open Elkies28.K28KummerWitnessData
open Elkies28.K28ActualCharacterData
open Elkies28.K28Small48463.All48463

/-- The complete actual 48463-fibre certificate for χ110. -/
theorem chi110_squareOnFibre_48463 : squareOnFibre chi110_integral 48463 := by
  intro v hv hnorm
  rw [← NumberField.RingOfIntegers.coe_eq_algebraMap, ← chi110Unit_value]
  exact chi110Unit_small48463_isSquare v (liesOver_of_below_eq v hnorm)

/-- The complete actual 48463-fibre certificate for χ101. -/
theorem chi101_squareOnFibre_48463 : squareOnFibre chi101_integral 48463 := by
  intro v hv hnorm
  rw [← NumberField.RingOfIntegers.coe_eq_algebraMap, ← chi101Unit_value]
  exact chi101Unit_small48463_isSquare v (liesOver_of_below_eq v hnorm)

#print sig chi110_squareOnFibre_48463
#print sig chi101_squareOnFibre_48463
#print axioms chi110_squareOnFibre_48463
#print axioms chi101_squareOnFibre_48463

end Elkies28.K28KummerCertificates
