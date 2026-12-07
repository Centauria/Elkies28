import K28SmallSquareCertificates
import K28TwoFibreExhaustion
import K28SimpleTwoProduct

/-! The already certified simple dyadic square and the real second-prime fibre.
The final theorems named `_of_second` deliberately retain their numerical
second-prime square as an input; this file does not claim that it is proved. -/

namespace Elkies28.K28KummerTwoCertified

open scoped NumberField
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open Elkies28.K28PrimeThree Elkies28.K28SimpleTwoPlace
open Elkies28.K28KummerCertificates Elkies28.K28KummerTwo
open Elkies28.K28KummerWitnessData

local instance : Algebra.IsIntegral ℤ (𝓞 K28Cubic.K) :=
  Algebra.IsIntegral.of_finite ℤ (𝓞 K28Cubic.K)
local instance : (Ideal.span {(2 : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime 2

noncomputable section
open scoped Classical

lemma secondTwo_under_absNorm : (secondTwo.asIdeal.under ℤ).absNorm = 2 := by
  letI : secondTwo.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := secondTwo_liesOver
  have hu : secondTwo.asIdeal.under ℤ = Ideal.span {(2 : ℤ)} :=
    (Ideal.over_def secondTwo.asIdeal (Ideal.span {(2 : ℤ)})).symm
  rw [hu]
  simpa using Ideal.absNorm_span_singleton (2 : ℤ)

lemma secondTwo_mem_smallKPlaces : secondTwo ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces := by
  apply (Elkies28.K28SmallRamifiedScout.mem_smallKPlaces_iff_natGenerator_under secondTwo).2
  left
  rw [K28NormParity.natGenerator_under_ofK28 secondTwo]
  exact secondTwo_under_absNorm

/-- This takes only the still-to-be-constructed concrete square at the genuine
other dyadic prime, not a class-group presentation or an independence guess. -/
theorem chi110_squareOnFibre_two_of_second
    (hsecond : IsSquare (algebraMap K28Cubic.K (New.LocField secondTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K chi110_integral))) :
    squareOnFibre chi110_integral 2 := by
  intro v hv hp
  have hl := liesOver_of_below_eq v hp
  rcases dyadic_fibre_cases v hl with heq | heq
  · subst v
    exact Elkies28.K28SimpleTwoArithmetic.chi110_simpleTwo_isSquare
  · subst v
    exact hsecond

/-- The other actual Kummer witness, with the precise remaining second-prime
local-square condition displayed in the signature. -/
theorem chi101_squareOnFibre_two_of_second
    (hsecond : IsSquare (algebraMap K28Cubic.K (New.LocField secondTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K chi101_integral))) :
    squareOnFibre chi101_integral 2 := by
  intro v hv hp
  have hl := liesOver_of_below_eq v hp
  rcases dyadic_fibre_cases v hl with heq | heq
  · subst v
    exact Elkies28.K28SimpleTwoArithmetic.chi101_simpleTwo_isSquare
  · subst v
    exact hsecond

#print sig secondTwo_under_absNorm
#print sig secondTwo_mem_smallKPlaces
#print sig chi110_squareOnFibre_two_of_second
#print sig chi101_squareOnFibre_two_of_second
#print axioms secondTwo_mem_smallKPlaces
#print axioms chi110_squareOnFibre_two_of_second
#print axioms chi101_squareOnFibre_two_of_second

end
end Elkies28.K28KummerTwoCertified
