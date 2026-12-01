import AwayTwoIntegralKernel
import Lib.General.Groups.ProfiniteCharacters

/-! # Away-from-two annihilation transfer through Pontryagin duality

This file proves the annihilator form of the dual comparison in DKSW Theorem
2.4.  No Fitting statement for the original module is used.
-/
noncomputable section

open scoped TensorProduct

namespace DKSW.AwayTwo

local notation "A" => Localization.Away (2 : ℤ)

/-- A power-of-two annihilator disappears after inverting two. -/
theorem one_tmul_eq_zero_of_two_pow_zsmul_eq_zero
    {Q : Type*} [AddCommGroup Q] {q : Q} {N : ℕ}
    (hN : ((2 : ℤ) ^ N) • q = 0) :
    (1 : A) ⊗ₜ[ℤ] q = 0 := by
  have hu : IsUnit (algebraMap ℤ A ((2 : ℤ) ^ N)) :=
    by simpa only [map_pow] using
      (IsLocalization.Away.algebraMap_pow_isUnit (S := A) (2 : ℤ) N)
  apply hu.smul_eq_zero.mp
  rw [TensorProduct.smul_tmul']
  have hcoeff : (algebraMap ℤ A ((2 : ℤ) ^ N)) • (1 : A) =
      ((2 : ℤ) ^ N) • (1 : A) := by
    simp [Algebra.smul_def]
  rw [hcoeff]
  have hmove : (((2 : ℤ) ^ N) • (1 : A)) ⊗ₜ[ℤ] q =
      (1 : A) ⊗ₜ[ℤ] (((2 : ℤ) ^ N) • q) :=
    TensorProduct.CompatibleSMul.smul_tmul _ _ _
  rw [hmove, hN, TensorProduct.tmul_zero]

/-- Finite groups have a uniform power-of-two exponent if each element has one. -/
theorem exists_uniform_two_pow_zsmul_eq_zero
    {Q : Type*} [AddCommGroup Q] [Finite Q]
    (h : ∀ q : Q, ∃ N : ℕ, ((2 : ℤ) ^ N) • q = 0) :
    ∃ N : ℕ, ∀ q : Q, ((2 : ℤ) ^ N) • q = 0 := by
  classical
  letI := Fintype.ofFinite Q
  let e : Q → ℕ := fun q ↦ (h q).choose
  let N := Finset.univ.sup e
  refine ⟨N, fun q ↦ ?_⟩
  have he : e q ≤ N := Finset.le_sup (f := e) (Finset.mem_univ q)
  calc
    ((2 : ℤ) ^ N) • q =
        (((2 : ℤ) ^ (N - e q)) * ((2 : ℤ) ^ e q)) • q := by
          rw [← pow_add, Nat.sub_add_cancel he]
    _ = ((2 : ℤ) ^ (N - e q)) • (((2 : ℤ) ^ e q) • q) := mul_smul _ _ _
    _ = 0 := by rw [(h q).choose_spec, smul_zero]


/-- Precomposition on the Pontryagin dual, as an integral linear map. -/
def dualPrecomp {M : Type*} [AddCommGroup M] (a : M →ₗ[ℤ] M) :
    (M →+ New.QZ) →ₗ[ℤ] (M →+ New.QZ) where
  toFun f := f.comp a.toAddMonoidHom
  map_add' f g := by ext x; rfl
  map_smul' z f := by ext x; rfl

@[simp] theorem dualPrecomp_apply {M : Type*} [AddCommGroup M]
    (a : M →ₗ[ℤ] M) (f : M →+ New.QZ) (x : M) :
    dualPrecomp a f x = f (a x) := rfl

/-- The integral endomorphism `1 + a`. -/
abbrev normMap {M : Type*} [AddCommGroup M] (a : M →ₗ[ℤ] M) : M →ₗ[ℤ] M :=
  LinearMap.id + a

/-- The integral image of `1 + a`. -/
abbrev normRange {M : Type*} [AddCommGroup M] (a : M →ₗ[ℤ] M) : Submodule ℤ M :=
  LinearMap.range (normMap a)

/-- **Dual annihilator transfer away from two.**  Let `M` be finite and let
`a,c` be commuting integral endomorphisms with `c² = 1`.  If the contragredient
of `a` annihilates `M∨/(1+c)M∨` after inverting two, then `a` annihilates
`M/(1+c)M` after inverting two. -/
theorem one_tmul_eq_zero_of_pontryagin
    {M : Type*} [AddCommGroup M] [Finite M] (a c : M →ₗ[ℤ] M)
    (hc : ∀ x, c (c x) = x) (hac : ∀ x, a (c x) = c (a x))
    (h : ∀ f : M →+ New.QZ,
      (1 : A) ⊗ₜ[ℤ] (Submodule.Quotient.mk (dualPrecomp a f) :
        (M →+ New.QZ) ⧸ normRange (dualPrecomp c)) = 0)
    (n : M) :
    (1 : A) ⊗ₜ[ℤ] (Submodule.Quotient.mk (a n) : M ⧸ normRange c) = 0 := by
  letI : Finite (M →+ New.QZ) := by infer_instance
  have hp : ∀ f : M →+ New.QZ, ∃ N : ℕ,
      ((2 : ℤ) ^ N) • (Submodule.Quotient.mk (dualPrecomp a f) :
        (M →+ New.QZ) ⧸ normRange (dualPrecomp c)) = 0 := by
    intro f
    exact DKSW.SourceAnnihilation.exists_two_pow_zsmul_eq_zero_of_one_tmul_eq_zero (h f)
  classical
  letI := Fintype.ofFinite (M →+ New.QZ)
  let e : (M →+ New.QZ) → ℕ := fun f ↦ (hp f).choose
  let N := Finset.univ.sup e
  have hN (f : M →+ New.QZ) :
      ((2 : ℤ) ^ N) • (Submodule.Quotient.mk (dualPrecomp a f) :
        (M →+ New.QZ) ⧸ normRange (dualPrecomp c)) = 0 := by
    have he : e f ≤ N := Finset.le_sup (f := e) (Finset.mem_univ f)
    calc
      ((2 : ℤ) ^ N) • (Submodule.Quotient.mk (dualPrecomp a f) :
          (M →+ New.QZ) ⧸ normRange (dualPrecomp c)) =
          (((2 : ℤ) ^ (N - e f)) * ((2 : ℤ) ^ e f)) •
            (Submodule.Quotient.mk (dualPrecomp a f) :
              (M →+ New.QZ) ⧸ normRange (dualPrecomp c)) := by
            rw [← pow_add, Nat.sub_add_cancel he]
      _ = ((2 : ℤ) ^ (N - e f)) • (((2 : ℤ) ^ e f) •
            (Submodule.Quotient.mk (dualPrecomp a f) :
              (M →+ New.QZ) ⧸ normRange (dualPrecomp c))) := mul_smul _ _ _
      _ = 0 := by rw [(hp f).choose_spec, smul_zero]
  apply one_tmul_eq_zero_of_two_pow_zsmul_eq_zero (N := N + 1)
  apply New.QZ.eq_zero_of_forall_hom_eq_zero
  intro u
  let f : M →+ New.QZ := u.comp (normRange c).mkQ.toAddMonoidHom
  have hz : (Submodule.Quotient.mk (((2 : ℤ) ^ N) • dualPrecomp a f) :
      (M →+ New.QZ) ⧸ normRange (dualPrecomp c)) = 0 := by
    rw [Submodule.Quotient.mk_smul]
    exact hN f
  have hmem : ((2 : ℤ) ^ N) • dualPrecomp a f ∈ normRange (dualPrecomp c) :=
    (Submodule.Quotient.mk_eq_zero _).mp hz
  obtain ⟨g, hg⟩ := hmem
  have heval := congrArg (fun k : M →+ New.QZ ↦ k n - dualPrecomp c k n) hg
  simp only [normMap, LinearMap.add_apply, LinearMap.id_apply, dualPrecomp_apply, map_zsmul,
    AddMonoidHom.add_apply, AddMonoidHom.coe_comp, Function.comp_apply, smul_apply, hac] at heval
  have hleft : g n + g (c n) - (g (c n) + g (c (c n))) = 0 := by
    rw [hc]
    abel
  rw [hleft] at heval
  have hq : (Submodule.Quotient.mk (a n) : M ⧸ normRange c) +
      Submodule.Quotient.mk (c (a n)) = 0 := by
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
    exact ⟨a n, by simp [normRange, normMap]⟩
  have hu : u (Submodule.Quotient.mk (a n)) + u (Submodule.Quotient.mk (c (a n))) = 0 := by
    simpa using congrArg u hq
  have hcneg : u (Submodule.Quotient.mk (c (a n))) = -u (Submodule.Quotient.mk (a n)) := by
    exact eq_neg_of_add_eq_zero_right hu
  rw [map_zsmul, pow_succ, mul_smul, two_zsmul]
  change 0 = ((2 : ℤ) ^ N) • f (a n) - ((2 : ℤ) ^ N) • f (a (c n)) at heval
  rw [hac n] at heval
  change 0 = ((2 : ℤ) ^ N) • u (Submodule.Quotient.mk (a n)) -
    ((2 : ℤ) ^ N) • u (Submodule.Quotient.mk (c (a n))) at heval
  rw [hcneg] at heval
  simpa [smul_neg, sub_neg_eq_add, smul_add] using heval.symm


/-- Adjoint-map form of `one_tmul_eq_zero_of_pontryagin`.  This version accepts
the source representation's own scalar endomorphisms on the dual, so no
quotient or type-synonym equality is needed. -/
theorem one_tmul_eq_zero_of_pontryagin_maps
    {M : Type*} [AddCommGroup M] [Finite M] (a c : M →ₗ[ℤ] M)
    (aV cV : (M →+ New.QZ) →ₗ[ℤ] (M →+ New.QZ))
    (hc : ∀ x, c (c x) = x) (hac : ∀ x, a (c x) = c (a x))
    (ha : ∀ f n, aV f n = f (a n)) (hcV : ∀ f n, cV f n = f (c n))
    (h : ∀ f : M →+ New.QZ,
      (1 : A) ⊗ₜ[ℤ] (Submodule.Quotient.mk (aV f) :
        (M →+ New.QZ) ⧸ normRange cV) = 0)
    (n : M) :
    (1 : A) ⊗ₜ[ℤ] (Submodule.Quotient.mk (a n) : M ⧸ normRange c) = 0 := by
  letI : Finite (M →+ New.QZ) := by infer_instance
  have hp : ∀ f : M →+ New.QZ, ∃ N : ℕ,
      ((2 : ℤ) ^ N) • (Submodule.Quotient.mk (aV f) :
        (M →+ New.QZ) ⧸ normRange cV) = 0 := by
    intro f
    exact DKSW.SourceAnnihilation.exists_two_pow_zsmul_eq_zero_of_one_tmul_eq_zero (h f)
  classical
  letI := Fintype.ofFinite (M →+ New.QZ)
  let e : (M →+ New.QZ) → ℕ := fun f ↦ (hp f).choose
  let N := Finset.univ.sup e
  have hN (f : M →+ New.QZ) :
      ((2 : ℤ) ^ N) • (Submodule.Quotient.mk (aV f) :
        (M →+ New.QZ) ⧸ normRange cV) = 0 := by
    have he : e f ≤ N := Finset.le_sup (f := e) (Finset.mem_univ f)
    calc
      ((2 : ℤ) ^ N) • (Submodule.Quotient.mk (aV f) :
          (M →+ New.QZ) ⧸ normRange cV) =
          (((2 : ℤ) ^ (N - e f)) * ((2 : ℤ) ^ e f)) •
            (Submodule.Quotient.mk (aV f) : (M →+ New.QZ) ⧸ normRange cV) := by
            rw [← pow_add, Nat.sub_add_cancel he]
      _ = ((2 : ℤ) ^ (N - e f)) • (((2 : ℤ) ^ e f) •
            (Submodule.Quotient.mk (aV f) : (M →+ New.QZ) ⧸ normRange cV)) := mul_smul _ _ _
      _ = 0 := by rw [(hp f).choose_spec, smul_zero]
  apply one_tmul_eq_zero_of_two_pow_zsmul_eq_zero (N := N + 1)
  apply New.QZ.eq_zero_of_forall_hom_eq_zero
  intro u
  let f : M →+ New.QZ := u.comp (normRange c).mkQ.toAddMonoidHom
  have hz : (Submodule.Quotient.mk (((2 : ℤ) ^ N) • aV f) :
      (M →+ New.QZ) ⧸ normRange cV) = 0 := by
    rw [Submodule.Quotient.mk_smul]
    exact hN f
  have hmem : ((2 : ℤ) ^ N) • aV f ∈ normRange cV :=
    (Submodule.Quotient.mk_eq_zero _).mp hz
  obtain ⟨g, hg⟩ := hmem
  have heval := congrArg (fun k : M →+ New.QZ ↦ k n - cV k n) hg
  have hleft : (normMap cV g) n - cV (normMap cV g) n = 0 := by
    simp only [normMap, LinearMap.add_apply, LinearMap.id_apply,
      AddMonoidHom.add_apply, hcV]
    rw [hc]
    abel
  rw [hleft] at heval
  have hq : (Submodule.Quotient.mk (a n) : M ⧸ normRange c) +
      Submodule.Quotient.mk (c (a n)) = 0 := by
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
    exact ⟨a n, by simp [normRange, normMap]⟩
  have hu : u (Submodule.Quotient.mk (a n)) + u (Submodule.Quotient.mk (c (a n))) = 0 := by
    simpa using congrArg u hq
  have hcneg : u (Submodule.Quotient.mk (c (a n))) = -u (Submodule.Quotient.mk (a n)) := by
    exact eq_neg_of_add_eq_zero_right hu
  rw [map_zsmul, pow_succ, mul_smul, two_zsmul]
  rw [map_zsmul] at heval
  change 0 = ((2 : ℤ) ^ N) • aV f n - ((2 : ℤ) ^ N) • cV (aV f) n at heval
  rw [ha, hcV, ha, hac n] at heval
  change 0 = ((2 : ℤ) ^ N) • u (Submodule.Quotient.mk (a n)) -
    ((2 : ℤ) ^ N) • u (Submodule.Quotient.mk (c (a n))) at heval
  rw [hcneg] at heval
  simpa [smul_neg, sub_neg_eq_add, smul_add] using heval.symm

#print axioms one_tmul_eq_zero_of_pontryagin_maps

#print axioms dualPrecomp
#print axioms one_tmul_eq_zero_of_pontryagin

#print axioms one_tmul_eq_zero_of_two_pow_zsmul_eq_zero
#print axioms exists_uniform_two_pow_zsmul_eq_zero

end DKSW.AwayTwo
