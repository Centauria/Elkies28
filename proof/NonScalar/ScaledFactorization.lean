import K28Cubic
import NonScalar.Factorization
import NonScalar.IdealBridge

/-!
# Finite-list integral factorizations over an arbitrary place family

The adapter keeps both key inputs explicit: pairwise distinctness of the places
actually occurring in the list, and a local divisibility certificate at every
listed place.  Absolute norm upgrades the resulting divisibility to equality.
No support, valuation, or global injectivity assumption is hidden here.
-/

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.ScaledFactorization

/-- The original-coordinate product is the generic prime-power product after
mapping each finite index to its actual maximal-order prime. -/
theorem integralPrimePowerProduct_eq_primePowerProduct
    (v : Fin 92641 → HeightOneSpectrum (𝓞 K28Cubic.K))
    (xs : List (Fin 92641 × ℕ)) :
    K28NonScalar.integralPrimePowerProduct v xs =
      K28NonScalar.Factorization.primePowerProduct
        (xs.map fun x => (v x.1, x.2)) := by
  simp only [K28NonScalar.integralPrimePowerProduct,
    K28NonScalar.Factorization.primePowerProduct,
    K28NonScalar.Factorization.powerProduct, List.map_map, Function.comp_def]

/-- Local prime-power divisibility and pairwise distinctness assemble into one
integral product divisibility. -/
theorem integralPrimePowerProduct_dvd_of_pairwise_ne
    (v : Fin 92641 → HeightOneSpectrum (𝓞 K28Cubic.K))
    (xs : List (Fin 92641 × ℕ)) (x : 𝓞 K28Cubic.K)
    (hdist : xs.Pairwise fun a b => v a.1 ≠ v b.1)
    (hfac : ∀ p ∈ xs, (v p.1).asIdeal ^ p.2 ∣ Ideal.span {x}) :
    K28NonScalar.integralPrimePowerProduct v xs ∣ Ideal.span {x} := by
  rw [integralPrimePowerProduct_eq_primePowerProduct]
  apply K28NonScalar.Factorization.primePowerProduct_dvd_of_pairwise_ne
  · simpa only [List.pairwise_map, Function.comp_def] using hdist
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hfac q hq

/-- The factor-assembly endpoint for a scaled integral numerator. -/
theorem integralPrimePowerProduct_eq_span_singleton
    (v : Fin 92641 → HeightOneSpectrum (𝓞 K28Cubic.K))
    (xs : List (Fin 92641 × ℕ)) (x : 𝓞 K28Cubic.K)
    (hdist : xs.Pairwise fun a b => v a.1 ≠ v b.1)
    (hfac : ∀ p ∈ xs, (v p.1).asIdeal ^ p.2 ∣ Ideal.span {x})
    (hnorm : (K28NonScalar.integralPrimePowerProduct v xs).absNorm =
      (Algebra.norm ℤ x).natAbs) :
    K28NonScalar.integralPrimePowerProduct v xs = Ideal.span {x} := by
  rw [integralPrimePowerProduct_eq_primePowerProduct] at hnorm ⊢
  apply K28NonScalar.Factorization.primePowerProduct_eq_span_singleton
  · simpa only [List.pairwise_map, Function.comp_def] using hdist
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hfac q hq
  · exact hnorm

#print axioms Elkies28.NonScalar.ScaledFactorization.integralPrimePowerProduct_dvd_of_pairwise_ne
#print axioms Elkies28.NonScalar.ScaledFactorization.integralPrimePowerProduct_eq_span_singleton

end Elkies28.NonScalar.ScaledFactorization
