import IntermediateFibres
import K28PrimeFromLinearFactor

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open Elkies28.K28PrimeThree Elkies28.ParityCertificate
open Elkies28.IntermediatePrimes
namespace Elkies28.ValuationCompleteness.Delta17
noncomputable section

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

def transportD : ℤ := 19940222574194020891509784532781330498769598033972123130
def transportC0 : ℤ := -1145624259865341587244270293863431463061873870719891075124748548730480
def transportC1 : ℤ := -557236480787927473647634638168624423363056

/-- An integral polynomial transport identity between the original root and
`IntermediatePrimes.delta`; the common denominator is prime to 17. -/
theorem delta_transport :
    (transportD : K28Cubic.K) * (theta : K28Cubic.K) =
      (transportC0 : K28Cubic.K) + (transportC1 : K28Cubic.K) * deltaK + deltaK ^ 2 := by
  have hc1 : (K28Cubic.c1 : K28Cubic.K) ≠ 0 := by
    norm_num [K28Cubic.c1]
  rw [theta_coe]
  unfold deltaK
  field_simp [hc1]
  have hr := root_cubic
  norm_num [K28Cubic.cubA, K28Cubic.cubC] at hr
  norm_num [transportD, transportC0, transportC1, deltaU, deltaV,
    K28Cubic.c1, K28Cubic.cubA, K28Cubic.cubC]
  linear_combination
    (-(AdjoinRoot.root K28Cubic.hQ + 57452932413502)) * hr

#print axioms delta_transport
end
end Elkies28.ValuationCompleteness.Delta17
