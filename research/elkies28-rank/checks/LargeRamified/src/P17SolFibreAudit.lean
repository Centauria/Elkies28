import P17SolFibre

open NumberField IsDedekindDomain
open Elkies28.IntermediatePrimes
open Elkies28.K28ActualKummerCharacter
open Elkies28.K28KummerWitnessData

namespace Elkies28.K28KummerCertificates

noncomputable section

/-- Audit-only expanded form of the full-fibre statement. -/
theorem chi110_squareOfSeventeen_expanded :
    ∀ v : HeightOneSpectrum (𝓞 K28Cubic.K), v ∈ smallKPlaces →
      (v.asIdeal.under ℤ).absNorm = 17 →
      IsSquare ((algebraMap K28Cubic.K (New.LocField v))
        ((algebraMap (𝓞 K28Cubic.K) K28Cubic.K) chi110_integral)) :=
  chi110_squareOfSeventeen

/-- Audit-only expanded form of the full-fibre statement. -/
theorem chi101_squareOfSeventeen_expanded :
    ∀ v : HeightOneSpectrum (𝓞 K28Cubic.K), v ∈ smallKPlaces →
      (v.asIdeal.under ℤ).absNorm = 17 →
      IsSquare ((algebraMap K28Cubic.K (New.LocField v))
        ((algebraMap (𝓞 K28Cubic.K) K28Cubic.K) chi101_integral)) :=
  chi101_squareOfSeventeen

#print sig chi110_squareOfSeventeen
#print sig chi101_squareOfSeventeen
#print sig chi110_squareOfSeventeen_expanded
#print sig chi101_squareOfSeventeen_expanded
#print axioms chi110_squareOfSeventeen
#print axioms chi101_squareOfSeventeen
#print axioms chi110_squareOfSeventeen_expanded
#print axioms chi101_squareOfSeventeen_expanded

end
end Elkies28.K28KummerCertificates
