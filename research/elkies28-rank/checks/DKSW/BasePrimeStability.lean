import SmoothUnitQuotient

/-!
# Base-prime stability for an algebra automorphism

`HeightOneSpectrum.under (𝓞 F)` is the ideal-level map used by
`New.FinPlace.below F`.  We prove stability under the actual `primeAct` action,
with the inverse convention required by `SmoothUnitQuotient`.
-/

open IsDedekindDomain NumberField

namespace DKSW

variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra F L]

/-- Source-shaped comap calculation: restriction to the ring of integers and
`Ideal.comap_comap` reduce the claim to the pointwise fixed-base property.
This is the ideal-level form of `FinPlace.comap` followed by `FinPlace.below`. -/
lemma under_comap_mapRingHom_of_fixes_base (σ : RingAut L)
    (hσ : ∀ x : F, σ (algebraMap F L x) = algebraMap F L x)
    (w : HeightOneSpectrum (𝓞 L)) :
    (HeightOneSpectrum.comap (RingOfIntegers.mapRingHom (σ : L →+* L))
      (RingOfIntegers.mapRingEquiv σ).surjective w).under (𝓞 F) = w.under (𝓞 F) := by
  apply HeightOneSpectrum.ext
  change Ideal.comap (algebraMap (𝓞 F) (𝓞 L))
      (Ideal.comap (RingOfIntegers.mapRingHom (σ : L →+* L)) w.asIdeal) =
    Ideal.comap (algebraMap (𝓞 F) (𝓞 L)) w.asIdeal
  rw [Ideal.comap_comap]
  have hcomp : (RingOfIntegers.mapRingHom (σ : L →+* L)).comp
      (algebraMap (𝓞 F) (𝓞 L)) = algebraMap (𝓞 F) (𝓞 L) := by
    ext x
    change σ (algebraMap F L (x : F)) = algebraMap F L (x : F)
    exact hσ (x : F)
  rw [hcomp]

/-- The source-shaped comap form specialized to an `F`-algebra automorphism. -/
lemma under_comap_mapRingHom_algEquiv (σ : L ≃ₐ[F] L)
    (w : HeightOneSpectrum (𝓞 L)) :
    (HeightOneSpectrum.comap (RingOfIntegers.mapRingHom (σ : L →+* L))
      (RingOfIntegers.mapRingEquiv σ.toRingEquiv).surjective w).under (𝓞 F) =
        w.under (𝓞 F) :=
  under_comap_mapRingHom_of_fixes_base σ.toRingEquiv σ.commutes w

/-- A ring automorphism fixing the embedded base preserves the prime below a
`primeAct`-translate.  The inverse-fixed statement is proved from the forward
one; no stability assertion is made for an arbitrary `RingAut`. -/
lemma under_primeAct_of_fixes_base (σ : RingAut L)
    (hσ : ∀ x : F, σ (algebraMap F L x) = algebraMap F L x)
    (w : HeightOneSpectrum (𝓞 L)) :
    (New.BrumerStark.primeAct σ w).under (𝓞 F) = w.under (𝓞 F) := by
  have hσinv : ∀ x : F, σ⁻¹ (algebraMap F L x) = algebraMap F L x := by
    intro x
    apply σ.injective
    rw [hσ x]
    exact RingEquiv.apply_symm_apply σ _
  apply HeightOneSpectrum.ext
  ext x
  change algebraMap (𝓞 F) (𝓞 L) x ∈ (New.BrumerStark.primeAct σ w).asIdeal ↔
    algebraMap (𝓞 F) (𝓞 L) x ∈ w.asIdeal
  rw [New.BrumerStark.mem_primeAct]
  have hfix : (New.BrumerStark.intEquiv σ).symm (algebraMap (𝓞 F) (𝓞 L) x) =
      algebraMap (𝓞 F) (𝓞 L) x := by
    apply RingOfIntegers.coe_injective
    change σ⁻¹ • (algebraMap F L (x : F)) = algebraMap F L (x : F)
    exact hσinv (x : F)
  rw [hfix]

/-- The `below`/`under` prime is invariant under `primeAct` by an actual
`F`-algebra automorphism. -/
lemma under_primeAct_algEquiv (σ : L ≃ₐ[F] L) (w : HeightOneSpectrum (𝓞 L)) :
    (New.BrumerStark.primeAct σ.toRingEquiv w).under (𝓞 F) = w.under (𝓞 F) :=
  under_primeAct_of_fixes_base σ.toRingEquiv σ.commutes w

/-- The inverse-direction form is exactly the local hypothesis in
`SmoothUnitQuotient`. -/
lemma under_primeAct_inv_algEquiv (σ : L ≃ₐ[F] L) (w : HeightOneSpectrum (𝓞 L)) :
    (New.BrumerStark.primeAct (σ.toRingEquiv)⁻¹ w).under (𝓞 F) = w.under (𝓞 F) := by
  apply under_primeAct_of_fixes_base
  exact σ.symm.commutes

/-- `primeAct σ⁻¹` preserves the set of primes above a fixed base prime. -/
lemma primeAct_inv_mem_basePrimes (σ : L ≃ₐ[F] L) (q : HeightOneSpectrum (𝓞 F)) :
    ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 F) = q},
      New.BrumerStark.primeAct (σ.toRingEquiv)⁻¹ w ∈
        {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 F) = q} := by
  intro w hw
  exact (under_primeAct_inv_algEquiv σ w).trans hw

/-- The smooth-unit quotient theorem, with its stability premise now discharged
for primes above a base prime by an `F`-algebra automorphism. -/
lemma div_unitAct_mem_smoothUnits_basePrimes (σ : L ≃ₐ[F] L)
    (q : HeightOneSpectrum (𝓞 F)) {z : Lˣ}
    (hz : z ∈ New.BrumerStark.smoothUnits L
      {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 F) = q}) :
    z / New.BrumerStark.unitAct σ.toRingEquiv z ∈ New.BrumerStark.smoothUnits L
      {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 F) = q} :=
  New.BrumerStark.div_unitAct_mem_smoothUnits_of_stable σ.toRingEquiv
    (primeAct_inv_mem_basePrimes σ q) hz

section Tower

variable {E : Type*} [Field E] [NumberField E] [Algebra F E] [Algebra E L]
  [IsScalarTower F E L]

omit [NumberField F] [NumberField L] [NumberField E] in
/-- Iterating `under` along a tower is the direct base-prime map. -/
lemma under_under_eq (w : HeightOneSpectrum (𝓞 L)) :
    (w.under (𝓞 E)).under (𝓞 F) = w.under (𝓞 F) := by
  apply HeightOneSpectrum.ext
  exact Ideal.under_under w.asIdeal

/-- The nested base-prime shape used by `layerPlacesAbove` is stable under the
inverse `primeAct` of every `F`-algebra automorphism.  It is not necessary for
the automorphism to be `E`-linear. -/
lemma primeAct_inv_mem_nestedBasePrimes (σ : L ≃ₐ[F] L)
    (q : HeightOneSpectrum (𝓞 F)) :
    ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) | (w.under (𝓞 E)).under (𝓞 F) = q},
      New.BrumerStark.primeAct (σ.toRingEquiv)⁻¹ w ∈
        {w : HeightOneSpectrum (𝓞 L) | (w.under (𝓞 E)).under (𝓞 F) = q} := by
  intro w hw
  change (w.under (𝓞 E)).under (𝓞 F) = q at hw
  change ((New.BrumerStark.primeAct (σ.toRingEquiv)⁻¹ w).under (𝓞 E)).under (𝓞 F) = q
  rw [under_under_eq] at hw ⊢
  exact (under_primeAct_inv_algEquiv σ w).trans hw

/-- Smooth-unit transport for the nested base-prime set. -/
lemma div_unitAct_mem_smoothUnits_nestedBasePrimes (σ : L ≃ₐ[F] L)
    (q : HeightOneSpectrum (𝓞 F)) {z : Lˣ}
    (hz : z ∈ New.BrumerStark.smoothUnits L
      {w : HeightOneSpectrum (𝓞 L) | (w.under (𝓞 E)).under (𝓞 F) = q}) :
    z / New.BrumerStark.unitAct σ.toRingEquiv z ∈ New.BrumerStark.smoothUnits L
      {w : HeightOneSpectrum (𝓞 L) | (w.under (𝓞 E)).under (𝓞 F) = q} :=
  New.BrumerStark.div_unitAct_mem_smoothUnits_of_stable σ.toRingEquiv
    (primeAct_inv_mem_nestedBasePrimes σ q) hz

end Tower
end DKSW

#print axioms DKSW.under_comap_mapRingHom_of_fixes_base
#print axioms DKSW.under_comap_mapRingHom_algEquiv
#print axioms DKSW.under_primeAct_of_fixes_base
#print axioms DKSW.under_primeAct_algEquiv
#print axioms DKSW.under_primeAct_inv_algEquiv
#print axioms DKSW.primeAct_inv_mem_basePrimes
#print axioms DKSW.div_unitAct_mem_smoothUnits_basePrimes
#print axioms DKSW.under_under_eq
#print axioms DKSW.primeAct_inv_mem_nestedBasePrimes
#print axioms DKSW.div_unitAct_mem_smoothUnits_nestedBasePrimes
