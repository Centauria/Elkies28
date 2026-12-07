/-
The norm-restricted closed Selmer group in the unique-factor case.

This file transports the *actual* `NormRestrictedSelmer` predicate across the
factor projection.  It does not assert any numerical class-group bound and does
not identify the closed group with the canonical elliptic Selmer group.
-/
import FactorProjection
import NormRestricted

open Polynomial
open WeierstrassCurve IsDedekindDomain

namespace Elkies28.NormalFactor

noncomputable section

variable {K : Type*} [Field K] (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]

/-- The norm-square condition on one irreducible factor. -/
noncomputable def FactorNormSquaredSelmer (p : W.f.Factors) :
    Subgroup (Units.modPow (AdjoinRoot (p : K[X])) 2) :=
  (Units.modPow.map (Algebra.norm K) 2).ker

/-- The factor-level ordinary closed Selmer group, cut down by the norm-square
condition.  Its second component is definitionally `selmerGroupAbove` for the
integral closure of the base ring in the factor field. -/
noncomputable def FactorNormRestrictedSelmer {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
    (S : Set (HeightOneSpectrum R)) (p : W.f.Factors) :
    Subgroup (Units.modPow (AdjoinRoot (p : K[X])) 2) :=
  FactorNormSquaredSelmer W p ⊓ W.selmerGroupFactor R S p

/-- In the irreducible case the norm on the etale algebra is the norm on its
unique factor. -/
theorem norm_eq_norm_factorProjection (hf : Irreducible W.f) (a : W.A) :
    Algebra.norm K a = Algebra.norm K
      (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f (factor W hf) a) := by
  classical
  letI : Finite W.f.Factors := Polynomial.Factors.finite W.f_ne_zero
  letI : Fintype W.f.Factors := Fintype.ofFinite _
  rw [AdjoinRoot.norm_eq_prod_norm_projFactor W.f_ne_zero W.squarefree_f]
  apply Finset.prod_eq_single (factor W hf)
  · intro p _ hp
    have heq : p = factor W hf := by
      apply Subtype.ext
      exact Polynomial.Factors.coe_eq hf W.monic_f p
    exact (hp heq).elim
  · simp

/-- The factor projection intertwines the two norm maps on square classes. -/
theorem map_norm_factorProjection (hf : Irreducible W.f) (m : W.M) :
    Units.modPow.map (Algebra.norm K) 2 (factorProjection W hf m) =
      Units.modPow.map (Algebra.norm K) 2 m := by
  induction m using QuotientGroup.induction_on with
  | H u =>
    change Units.modPow.map (Algebra.norm K) 2
      (AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2
        (QuotientGroup.mk u) (factor W hf)) =
      Units.modPow.map (Algebra.norm K) 2 (QuotientGroup.mk u)
    rw [AdjoinRoot.modPowEquivPiFactors_mk]
    rw [Units.modPow.map_mk, Units.modPow.map_mk]
    apply congrArg (fun z : Kˣ => (QuotientGroup.mk z : Units.modPow K 2))
    apply Units.ext
    exact (norm_eq_norm_factorProjection W hf (u : W.A)).symm

/-- Membership is exactly transported, not merely mapped in one direction. -/
theorem mem_factorNormRestrictedSelmer_factorProjection {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
    (S : Set (HeightOneSpectrum R)) (hf : Irreducible W.f) (m : W.M) :
    factorProjection W hf m ∈ FactorNormRestrictedSelmer W S (factor W hf) ↔
      m ∈ Elkies28.KummerNorm.NormRestrictedSelmer (W := W) (R := R) S := by
  have hnorm : factorProjection W hf m ∈ FactorNormSquaredSelmer W (factor W hf) ↔
      m ∈ Elkies28.KummerNorm.NormSquaredSelmer W := by
    change Units.modPow.map (Algebra.norm K) 2 (factorProjection W hf m) = 1 ↔
      Units.modPow.map (Algebra.norm K) 2 m = 1
    rw [map_norm_factorProjection]
  have hclosed : factorProjection W hf m ∈ W.selmerGroupFactor R S (factor W hf) ↔
      m ∈ W.selmerGroupA R S := by
    rw [W.mem_selmerGroupA_iff]
    constructor
    · intro h p
      have hp : p = factor W hf := by
        apply Subtype.ext
        exact Polynomial.Factors.coe_eq hf W.monic_f p
      rw [hp]
      exact h
    · intro h
      exact h (factor W hf)
  exact and_congr hnorm hclosed

/-- The actual norm-restricted subgroup, projected to the ordinary one-factor
model. -/
noncomputable def normRestrictedFactorProjection {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
    (S : Set (HeightOneSpectrum R)) (hf : Irreducible W.f) :
    Elkies28.KummerNorm.NormRestrictedSelmer (W := W) (R := R) S →*
      FactorNormRestrictedSelmer W S (factor W hf) where
  toFun m := ⟨factorProjection W hf m.1,
    (mem_factorNormRestrictedSelmer_factorProjection W S hf m.1).mpr m.2⟩
  map_one' := by apply Subtype.ext; exact map_one (factorProjection W hf)
  map_mul' m n := by apply Subtype.ext; exact map_mul (factorProjection W hf) m.1 n.1

theorem normRestrictedFactorProjection_injective {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
    (S : Set (HeightOneSpectrum R)) (hf : Irreducible W.f) :
    Function.Injective (normRestrictedFactorProjection W S hf) := by
  intro m n h
  apply Subtype.ext
  exact factorProjection_injective W hf (congrArg Subtype.val h)

theorem normRestrictedFactorProjection_surjective {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
    (S : Set (HeightOneSpectrum R)) (hf : Irreducible W.f) :
    Function.Surjective (normRestrictedFactorProjection W S hf) := by
  intro n
  obtain ⟨m, hm⟩ := factorProjection_surjective W hf n.1
  have hmem : m ∈ Elkies28.KummerNorm.NormRestrictedSelmer (W := W) (R := R) S := by
    rw [← mem_factorNormRestrictedSelmer_factorProjection W S hf m, hm]
    exact n.2
  exact ⟨⟨m, hmem⟩, Subtype.ext hm⟩

/-- **Main equivalence.**  The norm-restricted closed approximation on the
elliptic two-division algebra is isomorphic, with membership preserved, to the
norm-restricted ordinary `selmerGroupAbove` of its unique factor. -/
noncomputable def normRestrictedFactorEquiv {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
    (S : Set (HeightOneSpectrum R)) (hf : Irreducible W.f) :
    Elkies28.KummerNorm.NormRestrictedSelmer (W := W) (R := R) S ≃*
      FactorNormRestrictedSelmer W S (factor W hf) :=
  MulEquiv.ofBijective (normRestrictedFactorProjection W S hf)
    ⟨normRestrictedFactorProjection_injective W S hf,
      normRestrictedFactorProjection_surjective W S hf⟩

/-- The second component of the target really is the generic ordinary closed
Selmer group of the integral closure, by definition. -/
example {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
    (S : Set (HeightOneSpectrum R)) (hf : Irreducible W.f) :
    FactorNormRestrictedSelmer W S (factor W hf) =
      FactorNormSquaredSelmer W (factor W hf) ⊓ W.selmerGroupFactor R S (factor W hf) := rfl

#print axioms Elkies28.NormalFactor.norm_eq_norm_factorProjection
#print axioms Elkies28.NormalFactor.map_norm_factorProjection
#print axioms Elkies28.NormalFactor.mem_factorNormRestrictedSelmer_factorProjection
#print axioms Elkies28.NormalFactor.normRestrictedFactorEquiv

end

end Elkies28.NormalFactor
