import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# From even prime multiplicities to an ideal square

This file contains no K28-specific assumptions.  In particular it does not
assert that any concrete ideal is square.  It proves only the generic step:
if every multiplicity of an invertible fractional ideal is even, then an
explicit half-multiplicity product is a square root.
-/

open scoped nonZeroDivisors
open IsDedekindDomain

namespace Elkies28.ParityCertificate

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- A chosen half of an even integer-valued multiplicity function. -/
noncomputable def halfCount (I : FractionalIdeal R⁰ K)
    (h : ∀ v, Even (FractionalIdeal.count K v I))
    (v : HeightOneSpectrum R) : ℤ :=
  (h v).choose

lemma halfCount_spec (I : FractionalIdeal R⁰ K)
    (h : ∀ v, Even (FractionalIdeal.count K v I)) (v : HeightOneSpectrum R) :
    FractionalIdeal.count K v I = halfCount K I h v + halfCount K I h v :=
  (h v).choose_spec

lemma halfCount_eq_zero (I : FractionalIdeal R⁰ K)
    (h : ∀ v, Even (FractionalIdeal.count K v I)) {v : HeightOneSpectrum R}
    (hv : FractionalIdeal.count K v I = 0) : halfCount K I h v = 0 := by
  have hs := halfCount_spec K I h v
  rw [hv] at hs
  omega

lemma hasFiniteMulSupport_halfCount (I : FractionalIdeal R⁰ K)
    (h : ∀ v, Even (FractionalIdeal.count K v I)) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum R ↦
      v.unitOfPrime K ^ halfCount K I h v := by
  refine (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I)).subset
    fun v hv hc ↦ ?_
  exact hv (by simp only [hc, halfCount_eq_zero K I h, zpow_zero])

/-- Evenness of all prime multiplicities gives an explicit ideal square root. -/
theorem exists_square_of_even_count (I : (FractionalIdeal R⁰ K)ˣ)
    (h : ∀ v, Even (FractionalIdeal.count K v (I : FractionalIdeal R⁰ K))) :
    ∃ J : (FractionalIdeal R⁰ K)ˣ, I = J ^ 2 := by
  let r : HeightOneSpectrum R → ℤ := halfCount K (I : FractionalIdeal R⁰ K) h
  have hfin : Function.HasFiniteMulSupport fun v : HeightOneSpectrum R ↦
      v.unitOfPrime K ^ r v := hasFiniteMulSupport_halfCount K (I : FractionalIdeal R⁰ K) h
  refine ⟨∏ᶠ v : HeightOneSpectrum R, v.unitOfPrime K ^ r v, ?_⟩
  rw [FractionalIdeal.finprod_unitOfPrime_zpow_count I]
  calc
    (∏ᶠ v : HeightOneSpectrum R, v.unitOfPrime K ^
        FractionalIdeal.count K v (I : FractionalIdeal R⁰ K)) =
        ∏ᶠ v : HeightOneSpectrum R,
          (v.unitOfPrime K ^ r v) * (v.unitOfPrime K ^ r v) := by
      apply finprod_congr
      intro v
      simpa only [r, zpow_add] using congrArg (fun n : ℤ ↦ v.unitOfPrime K ^ n)
        (halfCount_spec K (I : FractionalIdeal R⁰ K) h v)
    _ = (∏ᶠ v : HeightOneSpectrum R, v.unitOfPrime K ^ r v) *
        (∏ᶠ v : HeightOneSpectrum R, v.unitOfPrime K ^ r v) :=
      finprod_mul_distrib hfin hfin
    _ = (∏ᶠ v : HeightOneSpectrum R, v.unitOfPrime K ^ r v) ^ 2 := (pow_two _).symm

/-- The principal-ideal form needed by a Kummer witness. -/
theorem principal_ideal_square_of_even_count (u : Kˣ)
    (h : ∀ v : HeightOneSpectrum R,
      Even (FractionalIdeal.count K v
        (toPrincipalIdeal R K u : FractionalIdeal R⁰ K))) :
    ∃ J : (FractionalIdeal R⁰ K)ˣ,
      toPrincipalIdeal R K u = J ^ 2 :=
  exists_square_of_even_count K _ h

#print axioms Elkies28.ParityCertificate.exists_square_of_even_count
#print axioms Elkies28.ParityCertificate.principal_ideal_square_of_even_count

end Elkies28.ParityCertificate
