import K28TwoActualSquares
import K28ThreeLocalSquares
import K28FiveLocalSquares
import P7SolFibre
import K28ElevenLocalSquares
import K28ThirteenLocalSquares
import P17SolFibre
import K28NineteenLocalSquares
import K28ActualSmallSquares48463

/-! The actual local-square hypotheses on all nine small rational fibres.
This is the complete finite exceptional set used by the Kummer/Artin bridge;
there is no enumeration of all rational primes. -/

namespace Elkies28.K28KummerCertificates

open scoped NumberField
open NumberField IsDedekindDomain
open Elkies28.K28KummerWitnessData

noncomputable section

/-- Every small place is a genuine local square for the first Kummer unit. -/
theorem chi110_allSmallSquares : allSmallSquares chi110_integral :=
  allSmallSquares_of_nine_fibres chi110_integral
    chi110_squareOfTwo chi110_squareOfThree
    Elkies28.K28KummerFive.chi110_squareOnFibre_five
    chi110_squareOfSeven chi110_squareOfEleven
    Elkies28.ThirteenLocalSquares.chi110_squareOnThirteen
    chi110_squareOfSeventeen
    Elkies28.K28Nineteen.chi110_nineteen_squareOnFibre
    chi110_squareOnFibre_48463

/-- Every small place is a genuine local square for the second Kummer unit. -/
theorem chi101_allSmallSquares : allSmallSquares chi101_integral :=
  allSmallSquares_of_nine_fibres chi101_integral
    chi101_squareOfTwo chi101_squareOfThree
    Elkies28.K28KummerFive.chi101_squareOnFibre_five
    chi101_squareOfSeven chi101_squareOfEleven
    Elkies28.ThirteenLocalSquares.chi101_squareOnThirteen
    chi101_squareOfSeventeen
    Elkies28.K28Nineteen.chi101_nineteen_squareOnFibre
    chi101_squareOnFibre_48463

#print sig chi110_allSmallSquares
#print sig chi101_allSmallSquares
#print axioms chi110_allSmallSquares
#print axioms chi101_allSmallSquares

end
end Elkies28.K28KummerCertificates
