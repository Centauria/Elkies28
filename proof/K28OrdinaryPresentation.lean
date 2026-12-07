import FullData.Matrix
import combinetree.K28T02N000

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Elkies28.K28OrdinaryPresentation
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open Elkies28.K28Column
noncomputable section

/-- All 92,945 original columns, in zero-based raw order. -/
noncomputable def rawData : List Column := Elkies28.K28T02N000.rawData

theorem rawData_length : rawData.length = 92945 :=
  Elkies28.K28T02N000.rawData_length

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range 92945 := by
  rw [List.range_eq_range']
  exact Elkies28.K28T02N000.rawData_rawColumns

/-- The genuine maximal-order prime at each original raw coordinate. -/
noncomputable def rawPrime (i : Fin 92945) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  (rawData.get (Fin.cast rawData_length.symm i)).prime

noncomputable def rawClass (i : Fin 92945) : Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  Additive.ofMul (rawPrime i).classGroupMk

/-- The literal retained family, using the accepted zero-column projection. -/
noncomputable def ordinaryPrime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K) :=
  fun j => rawPrime (FullData.keep j)

noncomputable def ordinaryClass : Fin 92638 → Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  fun j => Additive.ofMul (ordinaryPrime j).classGroupMk

/-- The actual ordinary free-class map on the 92,638 retained coordinates. -/
noncomputable def ordinaryPi : (Fin 92638 → ℤ) →ₗ[ℤ]
    Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  ∑ j, (LinearMap.proj j).smulRight (ordinaryClass j)

lemma ordinaryPi_apply (x : Fin 92638 → ℤ) :
    ordinaryPi x = ∑ j, x j • ordinaryClass j := by
  simp only [ordinaryPi, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]

#print sig Elkies28.K28OrdinaryPresentation.ordinaryPrime
#print sig Elkies28.K28OrdinaryPresentation.ordinaryPi
#print sig Elkies28.K28OrdinaryPresentation.ordinaryPi_apply
#print axioms Elkies28.K28OrdinaryPresentation.rawData_length
#print axioms Elkies28.K28OrdinaryPresentation.ordinaryPrime
#print axioms Elkies28.K28OrdinaryPresentation.ordinaryPi_apply

end
end Elkies28.K28OrdinaryPresentation
