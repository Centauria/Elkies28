import P7SolSquares
import K28SmallSquareCertificates

namespace Elkies28.K28KummerCertificates
noncomputable section
open K28KummerWitnessData SevenLocalSquares

theorem chi110_squareOfSeven : squareOnFibre chi110_integral 7 := by
  intro v _ hv
  exact chi110_square_over_seven v (liesOver_of_below_eq v hv)

theorem chi101_squareOfSeven : squareOnFibre chi101_integral 7 := by
  intro v _ hv
  exact chi101_square_over_seven v (liesOver_of_below_eq v hv)

#print sig chi110_squareOfSeven
#print sig chi101_squareOfSeven
#print axioms chi110_squareOfSeven
#print axioms chi101_squareOfSeven
end
end Elkies28.K28KummerCertificates
