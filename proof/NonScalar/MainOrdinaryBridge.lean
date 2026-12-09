import NonScalar.IdealBridge
import K28RawPrincipalRelations
import K28OrdinaryPresentation

/-!
Identify the generic sparse presentation with the genuine retained ordinary
presentation.  The proof uses only the public finite-family presentation
interface; it does not need the expensive full raw zero-extension assembly.
-/

open NumberField IsDedekindDomain
open scoped BigOperators

namespace K28NonScalar

noncomputable section

/-- The generic class attached to a height-one prime agrees with the main one. -/
theorem primeClass_eq_classGroupMk {R : Type*} [CommRing R]
    [IsDedekindDomain R] (v : HeightOneSpectrum R) :
    primeClass v = v.classGroupMk := by
  exact (HeightOneSpectrum.classGroupMk_eq_mk0 v).symm

@[simp] theorem ordinaryPi_apply {R : Type*} [CommRing R]
    [IsDedekindDomain R] {n : ℕ}
    (v : Fin n → HeightOneSpectrum R) (x : Fin n → ℤ) :
    ordinaryPi v x = ∑ j, x j • Additive.ofMul (v j).classGroupMk := by
  simp only [ordinaryPi, Fintype.linearCombination_apply,
    primeClass_eq_classGroupMk]

/-- The generic presentation is the universal finite-family presentation. -/
theorem ordinaryPi_eq_finitePi {R : Type*} [CommRing R]
    [IsDedekindDomain R] {n : ℕ} (v : Fin n → HeightOneSpectrum R) :
    ordinaryPi v = Elkies28.K28UniversalPrincipalRelations.finitePi v := by
  apply LinearMap.ext
  intro x
  simp only [ordinaryPi, Elkies28.K28UniversalPrincipalRelations.finitePi,
    Fintype.linearCombination_apply, primeClass_eq_classGroupMk]

/-- The generic and main retained presentations are the same linear map. -/
theorem ordinaryPi_main :
    ordinaryPi Elkies28.K28OrdinaryPresentation.ordinaryPrime =
      Elkies28.K28OrdinaryPresentation.ordinaryPi := by
  exact (ordinaryPi_eq_finitePi _).trans
    (Elkies28.K28UniversalPrincipalRelations.finitePi_eq_proj _)

/-- Conversion requested by the sparse non-scalar assembly. -/
theorem ordinaryPi_eq_main (xs : List (Fin 92638 × ℤ)) :
    ordinaryPi Elkies28.K28OrdinaryPresentation.ordinaryPrime (sparseRow xs) =
      Elkies28.K28OrdinaryPresentation.ordinaryPi (sparseRow xs) := by
  rw [ordinaryPi_main]

/-- Evaluate a main sparse row as the class of its fractional product. -/
theorem main_ordinaryPi_sparseRow (xs : List (Fin 92638 × ℤ)) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (sparseRow xs) =
      Additive.ofMul (ClassGroup.mk K28Cubic.K
        (primePowerProduct K28Cubic.K
          Elkies28.K28OrdinaryPresentation.ordinaryPrime xs)) := by
  rw [← ordinaryPi_eq_main]
  exact ordinaryPi_sparseRow K28Cubic.K
    Elkies28.K28OrdinaryPresentation.ordinaryPrime xs

end
end K28NonScalar

#print sig K28NonScalar.ordinaryPi_eq_main
#print sig K28NonScalar.main_ordinaryPi_sparseRow
#print axioms K28NonScalar.ordinaryPi_eq_main
#print axioms K28NonScalar.main_ordinaryPi_sparseRow
