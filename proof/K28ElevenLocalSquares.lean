import P11Chi110Actual
import P11Chi101Actual
import K28PrimeFibreCases
import K28SmallSquareCertificates

/-! Both genuine Kummer witnesses on the full maximal-order fibre above 11. -/

namespace Elkies28.K28KummerCertificates

open NumberField IsDedekindDomain
open K28KummerWitnessData ElevenFibreFinal.ActualCertificate

noncomputable section

private theorem eleven_cases (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v.asIdeal.LiesOver (Ideal.span {(11 : ℤ)})) :
    v = ElevenFibreFinal.vOne ∨ v = ElevenFibreFinal.vTwo :=
  K28NormCert.eq_of_mem_prime_fibre_pair 11 v _ _ hv
    K28SmallResidueTwo.Eleven.primesOverEleven_eq_pair

theorem chi110_squareOfEleven : squareOnFibre chi110_integral 11 := by
  intro v _ hv
  rcases eleven_cases v (liesOver_of_below_eq v hv) with rfl | rfl
  · exact chi110_at_vOne
  · exact chi110_at_vTwo

theorem chi101_squareOfEleven : squareOnFibre chi101_integral 11 := by
  intro v _ hv
  rcases eleven_cases v (liesOver_of_below_eq v hv) with rfl | rfl
  · exact chi101_at_vOne
  · exact chi101_at_vTwo

#print sig chi110_squareOfEleven
#print sig chi101_squareOfEleven
#print axioms chi110_squareOfEleven
#print axioms chi101_squareOfEleven

end
end Elkies28.K28KummerCertificates
