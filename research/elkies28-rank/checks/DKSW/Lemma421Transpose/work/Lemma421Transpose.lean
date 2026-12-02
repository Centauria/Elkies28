import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Exact.Basic

/-!
# The transpose-cokernel sequence in DKSW Lemma 4.21

Let `0 → U → V → Q → 0` be a split exact sequence of abelian groups and let
`k : Q → B` be arbitrary, with composite `d = k ∘ q`.  This file proves the
homological computation behind Lemma 4.21: the two transpose cokernels fit
into an exact sequence with `Hom_ℤ(U,ℤ)`.  An explicit left split is used for
surjectivity onto the unit dual.  In the paper's application the quotient `Q`
is free, which supplies this split.

No identification with `Ext¹` or the torsion Pontryagin dual is assumed.  The
left cokernel is kept literally as `coker(Hom(B,ℤ) → Hom(Q,ℤ))`.
-/

noncomputable section

namespace DKSW.Lemma421

open LinearMap

/-- The integral transpose cokernel of `f : X → Y`. -/
abbrev transposeCoker {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℤ X] [Module ℤ Y] (f : X →ₗ[ℤ] Y) :=
  (Module.Dual ℤ X) ⧸ LinearMap.range f.dualMap

/-- The map of transpose cokernels induced by precomposition with `q`.
The relation `q.dualMap ∘ k.dualMap = (k ∘ q).dualMap` is definitional. -/
def localCokernelMap {V Q B : Type*} [AddCommGroup V] [AddCommGroup Q] [AddCommGroup B]
    [Module ℤ V] [Module ℤ Q] [Module ℤ B] (q : V →ₗ[ℤ] Q) (k : Q →ₗ[ℤ] B) :
    transposeCoker k →ₗ[ℤ] transposeCoker (k.comp q) :=
  (LinearMap.range k.dualMap).mapQ (LinearMap.range (k.comp q).dualMap)
    q.dualMap (by
      rintro _ ⟨φ, rfl⟩
      exact ⟨φ, rfl⟩)

/-- Projection of the large transpose cokernel to the integral dual of `U`.
The composite differential kills `U`. -/
def transposeProjection {U V Q B : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup Q] [AddCommGroup B] [Module ℤ U] [Module ℤ V] [Module ℤ Q]
    [Module ℤ B] (i : U →ₗ[ℤ] V) (q : V →ₗ[ℤ] Q) (k : Q →ₗ[ℤ] B)
    (hki : (k.comp q).comp i = 0) :
    transposeCoker (k.comp q) →ₗ[ℤ] Module.Dual ℤ U :=
  (LinearMap.range (k.comp q).dualMap).liftQ i.dualMap (by
    rintro _ ⟨φ, rfl⟩
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro u
    have hu : (k.comp q) (i u) = 0 := by
      have h := LinearMap.congr_fun hki u
      exact h
    change φ ((k.comp q) (i u)) = 0
    rw [hu, map_zero])

/-- A left split makes the projection to the integral dual surjective. -/
theorem transposeProjection_surjective
    {U V Q B : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup Q] [AddCommGroup B] [Module ℤ U] [Module ℤ V] [Module ℤ Q]
    [Module ℤ B] (i : U →ₗ[ℤ] V) (q : V →ₗ[ℤ] Q) (k : Q →ₗ[ℤ] B)
    (hki : (k.comp q).comp i = 0) (l : V →ₗ[ℤ] U)
    (hl : l.comp i = LinearMap.id) :
    Function.Surjective (transposeProjection i q k hki) := by
  intro φ
  refine ⟨(LinearMap.range (k.comp q).dualMap).mkQ (φ.comp l), ?_⟩
  change i.dualMap (φ.comp l) = φ
  apply LinearMap.ext
  intro u
  change φ (l (i u)) = φ u
  exact congrArg φ (LinearMap.congr_fun hl u)

/-- Precomposition by a surjection descends injectively to the two transpose
cokernels.  Surjectivity is used only to cancel `q` after evaluating a dual
relation. -/
theorem localCokernelMap_injective
    {V Q B : Type*} [AddCommGroup V] [AddCommGroup Q] [AddCommGroup B]
    [Module ℤ V] [Module ℤ Q] [Module ℤ B] (q : V →ₗ[ℤ] Q) (k : Q →ₗ[ℤ] B)
    (hq : Function.Surjective q) :
    Function.Injective (localCokernelMap q k) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro y
  refine QuotientAddGroup.induction_on y ?_
  intro χ hy
  change localCokernelMap q k (Submodule.Quotient.mk χ) = 0 at hy
  change (LinearMap.range (k.comp q).dualMap).mkQ (q.dualMap χ) = 0 at hy
  have hmem : q.dualMap χ ∈ LinearMap.range (k.comp q).dualMap :=
    (Submodule.Quotient.mk_eq_zero _).1 hy
  obtain ⟨φ, hφ⟩ := hmem
  apply (Submodule.Quotient.mk_eq_zero _).2
  refine ⟨φ, ?_⟩
  apply LinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := hq z
  exact LinearMap.congr_fun hφ v

/-- **The Lemma 4.21 cokernel exact sequence.**  The kernel of the projection
from the large transpose cokernel to `Hom_ℤ(U,ℤ)` is exactly the small
transpose cokernel.  The proof descends a functional killed on `U` through
`V / ker q`; no extension-group formalism is needed. -/
theorem exact_localCokernelMap_transposeProjection
    {U V Q B : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup Q] [AddCommGroup B] [Module ℤ U] [Module ℤ V] [Module ℤ Q]
    [Module ℤ B] (i : U →ₗ[ℤ] V) (q : V →ₗ[ℤ] Q) (k : Q →ₗ[ℤ] B)
    (hki : (k.comp q).comp i = 0) (hq : Function.Surjective q)
    (hiq : Function.Exact i q) :
    Function.Exact (localCokernelMap q k) (transposeProjection i q k hki) := by
  intro y
  constructor
  · intro hy
    revert hy
    refine QuotientAddGroup.induction_on y ?_
    intro χ hy
    change i.dualMap χ = 0 at hy
    have hχ : χ.comp i = 0 := hy
    have hker : LinearMap.ker q ≤ LinearMap.ker χ := by
      intro v hv
      obtain ⟨u, hu⟩ := (hiq v).1 hv
      rw [LinearMap.mem_ker]
      rw [← hu]
      exact LinearMap.congr_fun hχ u
    letI : Module ℤ (V ⧸ LinearMap.ker q) :=
      Submodule.Quotient.module (LinearMap.ker q)
    let e := q.quotKerEquivOfSurjective hq
    let f₀ := (LinearMap.ker q).liftQ χ hker
    let f : Q →ₗ[ℤ] ℤ := f₀.comp e.symm.toLinearMap
    have hf (v : V) : f (q v) = χ v := by
      change f₀ (e.symm (q v)) = χ v
      rw [q.quotKerEquivOfSurjective_symm_apply hq]
      rfl
    refine ⟨(LinearMap.range k.dualMap).mkQ f, ?_⟩
    change (LinearMap.range (k.comp q).dualMap).mkQ (q.dualMap f) =
      (LinearMap.range (k.comp q).dualMap).mkQ χ
    rw [show q.dualMap f = χ from LinearMap.ext hf]
  · rintro ⟨x, rfl⟩
    refine QuotientAddGroup.induction_on x ?_
    intro φ
    change i.dualMap (q.dualMap φ) = 0
    apply LinearMap.ext
    intro u
    change φ (q (i u)) = 0
    rw [hiq.apply_apply_eq_zero, map_zero]

/-- Freeness of `Q` supplies the left split of the original exact sequence.
The proof uses projectivity for a section and the splitting lemma for the
corresponding retraction. -/
theorem exists_leftSplit_of_free
    {U V Q : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup Q]
    [Module ℤ U] [Module ℤ V] [Module ℤ Q] [Module.Free ℤ Q]
    (i : U →ₗ[ℤ] V) (q : V →ₗ[ℤ] Q) (hi : Function.Injective i)
    (hq : Function.Surjective q) (hiq : Function.Exact i q) :
    ∃ l : V →ₗ[ℤ] U, l.comp i = LinearMap.id := by
  obtain ⟨r, hr⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top_of_surjective q hq)
  let e := hiq.splitSurjectiveEquiv hi ⟨r, hr⟩
  let l := (hiq.splitInjectiveEquiv hq).symm e
  exact ⟨l.1, l.2⟩

/-- The full three-part homological conclusion, under exactly the freeness
replacement for the projectivity argument in Lemma 4.21. -/
theorem shortExact_localCokernelMap_transposeProjection_of_free
    {U V Q B : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup Q] [AddCommGroup B] [Module ℤ U] [Module ℤ V] [Module ℤ Q]
    [Module ℤ B] [Module.Free ℤ Q]
    (i : U →ₗ[ℤ] V) (q : V →ₗ[ℤ] Q) (k : Q →ₗ[ℤ] B)
    (hki : (k.comp q).comp i = 0) (hi : Function.Injective i)
    (hq : Function.Surjective q) (hiq : Function.Exact i q) :
    Function.Injective (localCokernelMap q k) ∧
      Function.Exact (localCokernelMap q k) (transposeProjection i q k hki) ∧
      Function.Surjective (transposeProjection i q k hki) := by
  obtain ⟨l, hl⟩ := exists_leftSplit_of_free i q hi hq hiq
  exact ⟨localCokernelMap_injective q k hq,
    exact_localCokernelMap_transposeProjection i q k hki hq hiq,
    transposeProjection_surjective i q k hki l hl⟩

#print axioms transposeCoker
#print axioms localCokernelMap
#print axioms transposeProjection
#print axioms transposeProjection_surjective
#print axioms localCokernelMap_injective
#print axioms exact_localCokernelMap_transposeProjection
#print axioms exists_leftSplit_of_free
#print axioms shortExact_localCokernelMap_transposeProjection_of_free

end DKSW.Lemma421
end
