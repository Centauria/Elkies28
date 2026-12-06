import P3Chi110Root0Full
import P3Chi101Root0Full
import P3Chi110Root1Full
import P3Chi101Root1Full
import P3Chi110Root2Full
import P3Chi101Root2Full

open Elkies28.K28KummerWitnessData NumberField IsDedekindDomain
noncomputable section
namespace Elkies28.P3LocalSquares

/-- The three explicit primes above 3 exhaust the local-square cases proved here. -/
theorem chi110_square_at_prime3 (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v = Elkies28.K28Evenness.Prime3Root0.v ∨
      v = Elkies28.K28Evenness.Prime3Root1.v ∨
      v = Elkies28.K28Evenness.Prime3Root2.v) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K chi110_integral)) := by
  rcases hv with rfl | rfl | rfl
  · exact chi110_p3r0_isSquare
  · exact chi110_p3r1_isSquare
  · exact Elkies28.PositivityScout.chi110_p3r2_isSquare

/-- The three explicit primes above 3 exhaust the local-square cases proved here. -/
theorem chi101_square_at_prime3 (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v = Elkies28.K28Evenness.Prime3Root0.v ∨
      v = Elkies28.K28Evenness.Prime3Root1.v ∨
      v = Elkies28.K28Evenness.Prime3Root2.v) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K chi101_integral)) := by
  rcases hv with rfl | rfl | rfl
  · exact chi101_p3r0_isSquare
  · exact chi101_p3r1_isSquare
  · exact Elkies28.PositivityScout.chi101_p3r2_isSquare

#print axioms chi110_square_at_prime3
#print axioms chi101_square_at_prime3
end Elkies28.P3LocalSquares
