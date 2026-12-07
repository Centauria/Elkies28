import K28SmallFibreCases
import K28SmallPlaceOdd
import K28SquareAtPrecision

/-!
 Assembly of actual local-square certificates, using the existing
 maximal-order classification of the nine small rational fibres.

 This file does not assert any numerical certificate.
 -/

namespace Elkies28.K28KummerCertificates

noncomputable section

open scoped Classical NumberField
open NumberField IsDedekindDomain

open Elkies28.K28ActualKummerCharacter

theorem liesOver_of_below_eq (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    {p : ℕ} (hp : (v.asIdeal.under ℤ).absNorm = p) :
    v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have h := Int.liesOver_span_absNorm v.asIdeal
  rw [hp] at h
  exact h

/-- The local-square condition on one actual small rational fibre. -/
def squareOnFibre (x : 𝓞 K28Cubic.K) (p : ℕ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K28Cubic.K), v ∈ smallKPlaces →
    (v.asIdeal.under ℤ).absNorm = p →
    IsSquare ((algebraMap K28Cubic.K (New.LocField v))
      ((algebraMap (𝓞 K28Cubic.K) K28Cubic.K) x))

/-- The predicate supplied to `quadLocalizedClassCharacter`, before any
 numerical witnesses are instantiated. -/
def allSmallSquares (x : 𝓞 K28Cubic.K) : Prop :=
  ∀ v ∈ smallKPlaces,
    IsSquare ((algebraMap K28Cubic.K (New.LocField v))
      ((algebraMap (𝓞 K28Cubic.K) K28Cubic.K) x))

theorem allSmallSquares_of_nine_fibres (x : 𝓞 K28Cubic.K)
    (h₂ : squareOnFibre x 2) (h₃ : squareOnFibre x 3)
    (h₅ : squareOnFibre x 5) (h₇ : squareOnFibre x 7)
    (h₁₁ : squareOnFibre x 11) (h₁₃ : squareOnFibre x 13)
    (h₁₇ : squareOnFibre x 17) (h₁₉ : squareOnFibre x 19)
    (h₄₈₄₆₃ : squareOnFibre x 48463) : allSmallSquares x := by
  intro v hv
  rcases K28NormCert.below_small_eq_nine v hv with h2 | h3 | h5 | h7 | h11 | h13 | h17 | h19 | h48463
  · exact h₂ v hv h2
  · exact h₃ v hv h3
  · exact h₅ v hv h5
  · exact h₇ v hv h7
  · exact h₁₁ v hv h11
  · exact h₁₃ v hv h13
  · exact h₁₇ v hv h17
  · exact h₁₉ v hv h19
  · exact h₄₈₄₆₃ v hv h48463

#print sig squareOnFibre
#print sig allSmallSquares
#print sig allSmallSquares_of_nine_fibres
#print axioms allSmallSquares_of_nine_fibres

end
end Elkies28.K28KummerCertificates
