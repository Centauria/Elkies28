import K28NineteenSimpleChi110
import K28NineteenSimpleChi101
import K28NineteenRamifiedChi110
import K28NineteenRamifiedChi101
import K28PrimeFibreCases
import K28SmallSquareCertificates

/-! Actual local squares of both K28 witnesses on the whole rational 19-fibre. -/

open NumberField IsDedekindDomain

namespace Elkies28.K28Nineteen

open K28KummerWitnessData K28KummerCertificates

/-- Exact maximal-order classification of height-one primes over 19. -/
theorem eq_ramified_or_simple (v : HeightOneSpectrum R)
    (hv : v.asIdeal.LiesOver (Ideal.span {(19 : ℤ)})) :
    v = ramified ∨ v = simple :=
  K28NormCert.eq_of_mem_prime_fibre_pair 19 v ramified simple hv primesOver_eq_pair

/-- The genuine χ110 witness is a square at every height-one place over 19. -/
theorem chi110_nineteen_isSquare (v : HeightOneSpectrum R)
    (hv : v.asIdeal.LiesOver (Ideal.span {(19 : ℤ)})) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap R K28Cubic.K chi110_integral)) := by
  rcases eq_ramified_or_simple v hv with rfl | rfl
  · exact Ramified.chi110_nineteen_ramified_isSquare
  · exact Simple.chi110_nineteen_simple_isSquare

/-- The genuine χ101 witness is a square at every height-one place over 19. -/
theorem chi101_nineteen_isSquare (v : HeightOneSpectrum R)
    (hv : v.asIdeal.LiesOver (Ideal.span {(19 : ℤ)})) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap R K28Cubic.K chi101_integral)) := by
  rcases eq_ramified_or_simple v hv with rfl | rfl
  · exact Ramified.chi101_nineteen_ramified_isSquare
  · exact Simple.chi101_nineteen_simple_isSquare

/-- χ110 in the small-fibre assembly interface. -/
theorem chi110_nineteen_squareOnFibre : squareOnFibre chi110_integral 19 := by
  intro v _ hv
  exact chi110_nineteen_isSquare v (liesOver_of_below_eq v hv)

/-- χ101 in the small-fibre assembly interface. -/
theorem chi101_nineteen_squareOnFibre : squareOnFibre chi101_integral 19 := by
  intro v _ hv
  exact chi101_nineteen_isSquare v (liesOver_of_below_eq v hv)

#print sig eq_ramified_or_simple
#print sig chi110_nineteen_isSquare
#print sig chi101_nineteen_isSquare
#print sig chi110_nineteen_squareOnFibre
#print sig chi101_nineteen_squareOnFibre
#print axioms eq_ramified_or_simple
#print axioms chi110_nineteen_isSquare
#print axioms chi101_nineteen_isSquare
#print axioms chi110_nineteen_squareOnFibre
#print axioms chi101_nineteen_squareOnFibre

end Elkies28.K28Nineteen
