import TauCeti.RingTheory.DedekindDomain.SInteger.Factorization
import K28EvenValuationSquare

/-!
# Even multiplicities away from `S`, after localization

The certificate only has to cover height-one primes outside `S`.  The
spectrum equivalence for `S`-integers and `integer_count_spanSingleton`
turn those entries into an ideal square over the genuine `S`-integer ring.
No class-group generation or element-level square root is assumed.
-/

open scoped nonZeroDivisors
open IsDedekindDomain

namespace Elkies28.ParityCertificate

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
variable (S : Set (HeightOneSpectrum R))

theorem localized_principal_ideal_square_of_even_count (u : Kˣ)
    (h : ∀ v : HeightOneSpectrum R, v ∉ S →
      Even (FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (u : K)))) :
    ∃ J : (FractionalIdeal (S.integer K)⁰ K)ˣ,
      toPrincipalIdeal (S.integer K) K u = J ^ 2 := by
  apply principal_ideal_square_of_even_count K
  intro P
  simp only [coe_toPrincipalIdeal]
  rw [← integerPrimeOverOfNotMem_integerPrimeUnder K S P,
    integer_count_spanSingleton K S (integerPrimeUnder_notMem K S P)]
  exact h _ (integerPrimeUnder_notMem K S P)

#print axioms Elkies28.ParityCertificate.localized_principal_ideal_square_of_even_count

end Elkies28.ParityCertificate
