import CoefficientBasis
import Lib.General.Algebra.FittingIdealLatticeDual

/-!
# Frobenius restriction/coinduction for group-ring duals

For a finite Frobenius algebra with a distinguished identity coordinate, this
file constructs a linear equivalence between the algebra-linear dual `M →ₗ[R] R`
and the coefficient-linear dual `M →ₗ[O] O`.  No basis or freeness of `M` is
assumed.  The group-ring and signed minus-group-ring instances are the
coefficient dictionaries used in the transpose step of DKSW Lemma 4.21.
-/

noncomputable section

namespace DKSW.Lemma421.Coefficient

open scoped BigOperators MonoidAlgebra

/-- A Frobenius basis with an identity coordinate.  The group ring has this
structure; later in this file we construct it for the signed minus quotient. -/
structure UnitFrobeniusBasis (O R : Type) [CommRing O] [CommRing R] [Algebra O R]
    extends New.Selmer.FrobeniusBasis O R where
  identityIndex : κ
  dual_identity : dual identityIndex = 1
  trace_basis (i : κ) : tr (b i) = if i = identityIndex then 1 else 0

namespace UnitFrobeniusBasis

variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
variable (F : UnitFrobeniusBasis O R)

/-- Expansion in the dual family, with coordinates detected by the trace. -/
lemma dual_expansion (x : R) :
    ∑ i, F.tr (x * F.b i) • F.dual i = x := by
  have hpair : ∀ z, F.tr ((∑ i, F.tr (x * F.b i) • F.dual i) * z) = F.tr (x * z) := by
    intro z
    calc
      F.tr ((∑ i, F.tr (x * F.b i) • F.dual i) * z) =
          ∑ i, F.tr (x * F.b i) * F.b.repr z i := by
        rw [Finset.sum_mul, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_mul_assoc, map_smul, smul_eq_mul]
        exact congrArg (F.tr (x * F.b i) * ·)
          (New.Selmer.FrobeniusBasis.repr_eq_tr F.toFrobeniusBasis z i).symm
      _ = ∑ i, F.b.repr z i • F.tr (x * F.b i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_eq_mul, mul_comm]
      _ = F.tr (x * z) := by
        conv_rhs => rw [← F.b.sum_repr z]
        rw [Finset.mul_sum, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_smul_comm, map_smul]
  apply F.b.repr.injective
  ext i
  rw [New.Selmer.FrobeniusBasis.repr_eq_tr F.toFrobeniusBasis,
    New.Selmer.FrobeniusBasis.repr_eq_tr F.toFrobeniusBasis]
  have h := hpair (F.dual i)
  simpa only [mul_comm] using h

variable {M : Type} [AddCommGroup M] [Module O M] [Module R M] [IsScalarTower O R M]

/-- The candidate coinduction map on coefficient-linear functionals. -/
def liftEval (φ : M →ₗ[O] O) (m : M) : R :=
  ∑ i, φ (F.dual i • m) • F.b i

lemma trace_dual_mul_liftEval (φ : M →ₗ[O] O) (m : M) (j : F.κ) :
    F.tr (F.dual j * liftEval F φ m) = φ (F.dual j • m) := by
  simp only [liftEval, Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single j]
  · rw [mul_smul_comm, map_smul, F.tr_mul_eq, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro i _ hij
    rw [mul_smul_comm, map_smul, F.tr_mul_eq, ite_eq_right (Ne.symm hij), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma trace_dual_mul_smul_liftEval (φ : M →ₗ[O] O) (r : R) (m : M) (j : F.κ) :
    F.tr (F.dual j * (r * liftEval F φ m)) = φ (F.dual j • r • m) := by
  calc
    F.tr (F.dual j * (r * liftEval F φ m)) =
        ∑ i, φ (F.dual i • m) * F.tr (F.dual j * (r * F.b i)) := by
      simp only [liftEval, Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mul_assoc]
    _ = φ ((∑ i, F.tr ((F.dual j * r) * F.b i) • F.dual i) • m) := by
      rw [Finset.sum_smul, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      calc
        φ (F.dual i • m) * F.tr (F.dual j * (r * F.b i)) =
            F.tr ((F.dual j * r) * F.b i) • φ (F.dual i • m) := by
          rw [smul_eq_mul, mul_assoc, mul_comm]
        _ = φ (F.tr ((F.dual j * r) * F.b i) • (F.dual i • m)) := by
          exact (φ.map_smul (F.tr ((F.dual j * r) * F.b i)) (F.dual i • m)).symm
        _ = φ ((F.tr ((F.dual j * r) * F.b i) • F.dual i) • m) := by
          exact congrArg φ (smul_assoc (F.tr ((F.dual j * r) * F.b i)) (F.dual i) m).symm
    _ = φ ((F.dual j * r) • m) := by rw [dual_expansion]
    _ = φ (F.dual j • r • m) := by rw [mul_smul]

/-- The coinduction map, with algebra-linearity proved rather than assumed. -/
def lift (φ : M →ₗ[O] O) : M →ₗ[R] R where
  toFun := liftEval F φ
  map_add' m n := by
    simp only [liftEval, smul_add, map_add, smul_add]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_smul]
  map_smul' r m := by
    apply F.b.repr.injective
    ext j
    rw [New.Selmer.FrobeniusBasis.repr_eq_tr F.toFrobeniusBasis,
      New.Selmer.FrobeniusBasis.repr_eq_tr F.toFrobeniusBasis]
    change F.tr (F.dual j * liftEval F φ (r • m)) =
      F.tr (F.dual j * (r * liftEval F φ m))
    rw [trace_dual_mul_liftEval, trace_dual_mul_smul_liftEval]

/-- Restriction of an algebra-linear map and then the trace is the canonical
coefficient-linear map. -/
def restrict : (M →ₗ[R] R) →ₗ[O] (M →ₗ[O] O) where
  toFun f := F.tr.comp (f.restrictScalars O)
  map_add' f g := by
    apply LinearMap.ext
    intro m
    simp
  map_smul' a f := by
    apply LinearMap.ext
    intro m
    simp

@[simp] lemma restrict_apply (f : M →ₗ[R] R) (m : M) : restrict F f m = F.tr (f m) := rfl

@[simp] lemma restrict_lift (φ : M →ₗ[O] O) : restrict F (lift F φ) = φ := by
  apply LinearMap.ext
  intro m
  change F.tr (liftEval F φ m) = φ m
  simp only [liftEval, map_sum]
  rw [Finset.sum_eq_single F.identityIndex]
  · rw [map_smul, F.trace_basis, ite_eq_left rfl, smul_eq_mul, mul_one,
      F.dual_identity, one_smul]
  · intro i _ hi
    rw [map_smul, F.trace_basis, ite_eq_right hi, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ F.identityIndex) h

@[simp] lemma lift_restrict (f : M →ₗ[R] R) : lift F (restrict F f) = f := by
  apply LinearMap.ext
  intro m
  apply F.b.repr.injective
  ext j
  rw [New.Selmer.FrobeniusBasis.repr_eq_tr F.toFrobeniusBasis (lift F (restrict F f) m) j,
    New.Selmer.FrobeniusBasis.repr_eq_tr F.toFrobeniusBasis (f m) j]
  change F.tr (F.dual j * liftEval F (restrict F f) m) = F.tr (F.dual j * f m)
  rw [trace_dual_mul_liftEval]
  change F.tr (f (F.dual j • m)) = F.tr (F.dual j * f m)
  rw [map_smul]
  rfl

/-- **Frobenius restriction/coinduction.**  This is an equality of actual Hom
modules on the same coefficients, not a character-by-character argument. -/
def dualCoinductionEquiv : (M →ₗ[R] R) ≃ₗ[O] (M →ₗ[O] O) :=
  LinearEquiv.ofBijective (restrict F) ⟨
    fun f g hfg => by
      rw [← lift_restrict F f, hfg, lift_restrict],
    fun φ => ⟨lift F φ, restrict_lift F φ⟩⟩

@[simp] lemma dualCoinductionEquiv_apply (f : M →ₗ[R] R) :
    dualCoinductionEquiv F f = restrict F f := rfl

@[simp] lemma dualCoinductionEquiv_symm_apply (φ : M →ₗ[O] O) :
    (dualCoinductionEquiv F).symm φ = lift F φ := by
  apply (dualCoinductionEquiv F).injective
  rw [LinearEquiv.apply_symm_apply, dualCoinductionEquiv_apply, restrict_lift]

/-- Naturality under precomposition: the dictionary sends the algebra-linear
transpose differential to the coefficient-linear transpose differential on
the literal source module. -/
lemma dualCoinductionEquiv_naturality {N : Type} [AddCommGroup N] [Module O N]
    [Module R N] [IsScalarTower O R N] (f : N →ₗ[R] M) (h : M →ₗ[R] R) :
    dualCoinductionEquiv F (h.comp f) =
      (dualCoinductionEquiv F h).comp (f.restrictScalars O) := rfl

end UnitFrobeniusBasis

/-- The ordinary group ring with its coefficient-at-one trace. -/
def groupRingUnitBasis (O G : Type) [CommRing O] [CommGroup G]
    [Fintype G] [DecidableEq G] : UnitFrobeniusBasis O (MonoidAlgebra O G) where
  κ := G
  fintypeκ := inferInstance
  decEqκ := inferInstance
  tr := New.Selmer.groupRingTrace O G
  b := MonoidAlgebra.basis G O
  dual g := MonoidAlgebra.single g⁻¹ (1 : O)
  tr_mul_eq := (New.Selmer.groupRingFrobeniusBasis O G).tr_mul_eq
  identityIndex := 1
  dual_identity := by
    change MonoidAlgebra.single (1 : G)⁻¹ (1 : O) = 1
    rw [inv_one, ← MonoidAlgebra.one_def]
  trace_basis g := by
    change (MonoidAlgebra.basis G O g).coeff (1 : G) =
      if g = (1 : G) then 1 else 0
    rw [MonoidAlgebra.basis_apply]
    change (MonoidAlgebra.single g (1 : O)).coeff (1 : G) =
      if g = (1 : G) then 1 else 0
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The actual integral/group-ring dual dictionary, for arbitrary modules over
the same group ring and with no module-freeness assumption. -/
def groupRingDualCoinductionEquiv (O G : Type) [CommRing O] [CommGroup G]
    [Fintype G] [DecidableEq G] (M : Type) [AddCommGroup M] [Module O M]
    [Module (MonoidAlgebra O G) M] [IsScalarTower O (MonoidAlgebra O G) M] :
    (M →ₗ[MonoidAlgebra O G] MonoidAlgebra O G) ≃ₗ[O] (M →ₗ[O] O) :=
  UnitFrobeniusBasis.dualCoinductionEquiv (groupRingUnitBasis O G)

@[simp] lemma groupRingDualCoinductionEquiv_apply (O G : Type) [CommRing O] [CommGroup G]
    [Fintype G] [DecidableEq G] (M : Type) [AddCommGroup M] [Module O M]
    [Module (MonoidAlgebra O G) M] [IsScalarTower O (MonoidAlgebra O G) M]
    (f : M →ₗ[MonoidAlgebra O G] MonoidAlgebra O G) (m : M) :
    groupRingDualCoinductionEquiv O G M f m = New.Selmer.groupRingTrace O G (f m) := rfl

end DKSW.Lemma421.Coefficient

end
