import K28ActualCharacterData
import K28SmallSquareCertificates

import P5Chi110VTwoFull
import P5Chi101VTwoFull
import P5Chi110VThreeFull
import P5Chi101VThreeFull
import P5Chi110VFourFull
import P5Chi101VFourFull
import K28PrimeFibreCases

namespace Elkies28.K28KummerFive

open NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors

set_option maxRecDepth 1000000

noncomputable section
open scoped Classical

open Elkies28.K28KummerWitnessData
open Elkies28.K28KummerCertificates
open Elkies28.K28SmallRamifiedScout

private lemma eq_of_liesOver_five
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v.asIdeal.LiesOver (Ideal.span {(5 : ℤ)})) :
    v = PrimeFive.vTwo ∨ v = PrimeFive.vThree ∨ v = PrimeFive.vFour := by
  have hmem : v.asIdeal ∈
      (Ideal.span {(5 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ⟨v.isPrime, hv⟩
  rw [PrimeFive.primesOverFive_eq_triple] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h
  · exact Or.inl (HeightOneSpectrum.ext h)
  · exact Or.inr (Or.inl (HeightOneSpectrum.ext h))
  · exact Or.inr (Or.inr (HeightOneSpectrum.ext h))

theorem chi110_squareOnFibre_five : squareOnFibre chi110_integral 5 := by
  intro v _hv hnorm
  rcases eq_of_liesOver_five v (liesOver_of_below_eq v hnorm) with h | h | h
  · subst v
    exact SmallFiveSquareScout.chi110_p5vTwo_isSquare
  · subst v
    exact FiveRepair.VThree.chi110_p5vThree_isSquare
  · subst v
    exact FiveRepair.VFour.chi110_p5vFour_isSquare

theorem chi101_squareOnFibre_five : squareOnFibre chi101_integral 5 := by
  intro v _hv hnorm
  rcases eq_of_liesOver_five v (liesOver_of_below_eq v hnorm) with h | h | h
  · subst v
    exact SmallFiveSquareScout.chi101_p5vTwo_isSquare
  · subst v
    exact FiveRepair.VThree.chi101_p5vThree_isSquare
  · subst v
    exact FiveRepair.VFour.chi101_p5vFour_isSquare

#print sig chi110_squareOnFibre_five
#print sig chi101_squareOnFibre_five
#print axioms chi110_squareOnFibre_five
#print axioms chi101_squareOnFibre_five

end
end Elkies28.K28KummerFive
