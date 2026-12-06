import K28SmallSquareCertificates
import K28ThreeFibreExhaustion
import P3AllActualSquares

/-! Actual Kummer local squares on the complete fibre above three. -/

namespace Elkies28.K28KummerCertificates

noncomputable section
open scoped Classical

open Elkies28.K28KummerWitnessData Elkies28.K28Evenness

/-- All actual small places above three, not just a list filled at random. -/
theorem chi110_squareOfThree : squareOnFibre chi110_integral 3 := by
  intro v hv hp
  exact P3LocalSquares.chi110_square_at_prime3 v
    (K28KummerThree.eq_root_of_liesOver_three v (liesOver_of_below_eq v hp))

/-- The second actual Kummer element on the same complete fibre. -/
theorem chi101_squareOfThree : squareOnFibre chi101_integral 3 := by
  intro v hv hp
  exact P3LocalSquares.chi101_square_at_prime3 v
    (K28KummerThree.eq_root_of_liesOver_three v (liesOver_of_below_eq v hp))

#print sig chi110_squareOfThree
#print sig chi101_squareOfThree
#print axioms chi110_squareOfThree
#print axioms chi101_squareOfThree

end
end Elkies28.K28KummerCertificates
