import NormalDescent

open Polynomial

namespace Elkies28.NormalFactor

open WeierstrassCurve

variable {K : Type*} [Field K] (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]

/-- The preferred factor of an irreducible two-division cubic. -/
noncomputable abbrev factor (hf : Irreducible W.f) : W.f.Factors :=
  ⟨W.f, W.monic_f, hf, dvd_rfl⟩

/-- Projection to the full factor when the cubic is irreducible. -/
noncomputable def factorProjection (hf : Irreducible W.f) :
    W.M →* Units.modPow (AdjoinRoot W.f) 2 where
  toFun m := AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 m (factor W hf)
  map_one' := by simp only [map_one, Pi.one_apply]
  map_mul' m n := by simp only [map_mul, Pi.mul_apply]

/-- In the irreducible case, this one projection determines a Kummer class. -/
theorem factorProjection_injective (hf : Irreducible W.f) :
    Function.Injective (factorProjection W hf) := by
  intro m n h
  apply (AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).injective
  funext p
  have hp : p = factor W hf := Subtype.ext (Polynomial.Factors.coe_eq hf W.monic_f p)
  rw [hp]
  exact h

/-! The following strengthened projection also preserves the closed Selmer predicate. -/

/-- Every Kummer square class in this factor is hit by the projection. -/
theorem factorProjection_surjective (hf : Irreducible W.f) :
    Function.Surjective (factorProjection W hf) := by
  intro u
  let lift : (p : W.f.Factors) → Units.modPow (AdjoinRoot (p : K[X])) 2 :=
    fun p => by
      have hp : p = factor W hf := Subtype.ext (Polynomial.Factors.coe_eq hf W.monic_f p)
      rw [hp]
      exact u
  refine ⟨(AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).symm lift, ?_⟩
  change ((AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2)
    ((AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).symm lift))
      (factor W hf) = u
  rw [MulEquiv.apply_symm_apply]
  rfl

/-- The complete projection of an irreducible factor, now retaining the closed
Selmer membership condition, with its target being the whole generic factor group. -/
noncomputable def selmerFactorProjection {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum R)) (hf : Irreducible W.f) :
    W.selmerGroupA R S →* W.selmerGroupFactor R S (factor W hf) where
  toFun m := ⟨factorProjection W hf m.1,
    (W.mem_selmerGroupA_iff R S m.1).mp m.2 (factor W hf)⟩
  map_one' := by apply Subtype.ext; exact map_one (factorProjection W hf)
  map_mul' m n := by apply Subtype.ext; exact map_mul (factorProjection W hf) m.1 n.1

theorem selmerFactorProjection_injective {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum R)) (hf : Irreducible W.f) :
    Function.Injective (selmerFactorProjection W S hf) := by
  intro m n h
  apply Subtype.ext
  exact factorProjection_injective W hf (congrArg Subtype.val h)

theorem selmerFactorProjection_surjective {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum R)) (hf : Irreducible W.f) :
    Function.Surjective (selmerFactorProjection W S hf) := by
  intro u
  obtain ⟨m, hm⟩ := factorProjection_surjective W hf u.1
  have hmem : m ∈ W.selmerGroupA R S := by
    rw [W.mem_selmerGroupA_iff R S]
    intro p
    have hp : p = factor W hf := Subtype.ext (Polynomial.Factors.coe_eq hf W.monic_f p)
    subst p
    change factorProjection W hf m ∈ W.selmerGroupFactor R S (factor W hf)
    rw [hm]
    exact u.2
  exact ⟨⟨m, hmem⟩, Subtype.ext hm⟩

/-- The one-factor closed object is exactly the generic closed S-integral group.
This does not yet identify its integer ring with the usual maximal order. -/
noncomputable def selmerFactorEquiv {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum R)) (hf : Irreducible W.f) :
    W.selmerGroupA R S ≃* W.selmerGroupFactor R S (factor W hf) :=
  MulEquiv.ofBijective (selmerFactorProjection W S hf)
    ⟨selmerFactorProjection_injective W S hf, selmerFactorProjection_surjective W S hf⟩

#print axioms Elkies28.NormalFactor.factorProjection_injective
#print axioms Elkies28.NormalFactor.factorProjection_surjective
#print axioms Elkies28.NormalFactor.selmerFactorProjection_injective
#print axioms Elkies28.NormalFactor.selmerFactorProjection_surjective
#print axioms Elkies28.NormalFactor.selmerFactorEquiv

end Elkies28.NormalFactor
