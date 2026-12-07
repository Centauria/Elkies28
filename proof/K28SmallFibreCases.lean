import K28NormParitySmallSupport

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28NormCert

open K28NormParity K28ActualKummerCharacter K28SmallRamifiedScout

/-- Every retained small K28 prime lies over one of the actual nine rational
coordinates. This stays at height-one ideals; it does not infer a K--D factor
from the congruence class of theta. -/
theorem below_small_eq_nine (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ smallKPlaces) :
    below v = 2 ∨ below v = 3 ∨ below v = 5 ∨ below v = 7 ∨
      below v = 11 ∨ below v = 13 ∨ below v = 17 ∨ below v = 19 ∨
        below v = 48463 := by
  have hv' := hv
  rw [mem_smallKPlaces_iff_natGenerator_under, natGenerator_under_ofK28] at hv'
  exact hv'

/-- The reconstructed ideal over such a retained small prime is the genuine
localization support, with no representation by abstract prime labels. -/
theorem small_fibre_cases (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ smallKPlaces) :
    ∃ p : ℕ, p.Prime ∧
      (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨
        p = 17 ∨ p = 19 ∨ p = 48463) ∧
      v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  refine ⟨below v, below_prime v, below_small_eq_nine v hv, ?_⟩
  rw [Int.ideal_span_absNorm_eq_self]
  infer_instance

#print sig below_small_eq_nine
#print axioms below_small_eq_nine
#print sig small_fibre_cases
#print axioms small_fibre_cases

end Elkies28.K28NormCert
