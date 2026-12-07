import K28DyadicActual
import K28TwoLocalSquares

/-! The two genuinely different constructions of the other dyadic prime are
identified by the already proved two-prime exhaustion, not by assuming that
their class-group classes or their Kummer values are independent. -/

open scoped NumberField
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open Elkies28.K28SimpleTwoPlace Elkies28.K28KummerWitnessData

namespace Elkies28.RamifiedTwoRepair

open K28Cubic IntermediatePrimes

lemma ramifiedTwo_liesOver_span :
    ramifiedTwo.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) :=
  ramifiedTwoOver.2.2

lemma ramifiedTwo_ne_simpleTwo : ramifiedTwo ≠ simpleTwo := by
  intro heq
  apply ramifiedTwoOver_ne_simple
  apply Subtype.ext
  change ramifiedTwo.asIdeal = (simpleFiber : Ideal (𝓞 K28Cubic.K))
  rw [simpleFiber_eq]
  exact congrArg HeightOneSpectrum.asIdeal heq

lemma ramifiedTwo_eq_secondTwo :
    ramifiedTwo = Elkies28.K28KummerTwo.secondTwo :=
  Elkies28.K28KummerTwo.eq_secondTwo_of_ne_simpleTwo ramifiedTwo
    ramifiedTwo_liesOver_span ramifiedTwo_ne_simpleTwo

#print sig ramifiedTwo_eq_secondTwo
#print axioms ramifiedTwo_eq_secondTwo

end Elkies28.RamifiedTwoRepair

namespace Elkies28.K28KummerCertificates

open Elkies28.RamifiedTwoRepair

/-- Both original Kummer witnesses are squares at every genuine prime above 2. -/
theorem chi110_squareOfTwo : squareOnFibre chi110_integral 2 := by
  apply Elkies28.K28KummerTwoCertified.chi110_squareOnFibre_two_of_second
  rw [← Elkies28.RamifiedTwoRepair.ramifiedTwo_eq_secondTwo]
  exact chi110_ramifiedTwo_isSquare

theorem chi101_squareOfTwo : squareOnFibre chi101_integral 2 := by
  apply Elkies28.K28KummerTwoCertified.chi101_squareOnFibre_two_of_second
  rw [← Elkies28.RamifiedTwoRepair.ramifiedTwo_eq_secondTwo]
  exact chi101_ramifiedTwo_isSquare

#print sig chi110_squareOfTwo
#print sig chi101_squareOfTwo
#print axioms chi110_squareOfTwo
#print axioms chi101_squareOfTwo

end Elkies28.K28KummerCertificates
