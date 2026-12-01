import AwayTwoDuality
import New.Congruences.FirstOrder.StickelbergerDepletion
import New.Congruences.FirstOrder.RitterWeissMinus

/-! # Group-ring form of the away-from-two dual annihilator transfer -/
noncomputable section

open scoped TensorProduct MonoidAlgebra

namespace DKSW.AwayTwo

open New.OddPart New.OddPart.RitterWeiss.Tate

local notation "A" => Localization.Away (2 : ℤ)

variable {D N : Type} [CommGroup D] [AddCommGroup N] [Module ℤ[D] N]

/-- The integral linear map given by a group-ring scalar. -/
abbrev moduleScalar (θ : ℤ[D]) : N →ₗ[ℤ] N := Algebra.lsmul ℤ ℤ N θ

@[simp] theorem moduleScalar_apply (θ : ℤ[D]) (n : N) : moduleScalar θ n = θ • n := rfl

/-- The source `normImage` is the range used by the elementary dual theorem. -/
theorem normRange_moduleScalar_of_eq_normImage (c : D) :
    normRange (moduleScalar (N := N) (MonoidAlgebra.of ℤ D c)) = normImage c N := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simp [normMap, normImage]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simp [normMap, normImage]⟩

/-- Group-ring form of `one_tmul_eq_zero_of_pontryagin`, with the original
source's literal integral minus quotient. -/
theorem one_tmul_eq_zero_of_groupRing_pontryagin
    [Finite N] (c : D) (hc : c * c = 1) (θ : ℤ[D])
    (h : ∀ f : N →+ New.QZ,
      (1 : A) ⊗ₜ[ℤ] (Submodule.Quotient.mk (dualPrecomp (moduleScalar θ) f) :
        (N →+ New.QZ) ⧸ normRange (dualPrecomp (moduleScalar (MonoidAlgebra.of ℤ D c)))) = 0)
    (n : N) :
    (1 : A) ⊗ₜ[ℤ] (Submodule.Quotient.mk (θ • n) : N ⧸ normImage c N) = 0 := by
  have hcc : ∀ x : N, moduleScalar (MonoidAlgebra.of ℤ D c)
      (moduleScalar (MonoidAlgebra.of ℤ D c) x) = x := by
    intro x
    rw [moduleScalar_apply, moduleScalar_apply, ← mul_smul, ← map_mul, hc, map_one, one_smul]
  have hcomm : ∀ x : N, moduleScalar θ (moduleScalar (MonoidAlgebra.of ℤ D c) x) =
      moduleScalar (MonoidAlgebra.of ℤ D c) (moduleScalar θ x) := by
    intro x
    rw [moduleScalar_apply, moduleScalar_apply, moduleScalar_apply, moduleScalar_apply,
      ← mul_smul, ← mul_smul, mul_comm θ]
  rw [← normRange_moduleScalar_of_eq_normImage]
  exact one_tmul_eq_zero_of_pontryagin (moduleScalar θ)
    (moduleScalar (MonoidAlgebra.of ℤ D c)) hcc hcomm h n


/-- The contragredient representation on the full Pontryagin dual. -/
def contragredient : Representation ℤ D (N →+ New.QZ) where
  toFun g := dualPrecomp (moduleScalar (MonoidAlgebra.of ℤ D g⁻¹))
  map_one' := by
    ext f n
    change f ((MonoidAlgebra.of ℤ D (1 : D)⁻¹) • n) = f n
    simp only [inv_one, map_one, one_smul]
  map_mul' g k := by
    ext f n
    change f ((MonoidAlgebra.of ℤ D (g * k)⁻¹) • n) =
      f ((MonoidAlgebra.of ℤ D k⁻¹) • ((MonoidAlgebra.of ℤ D g⁻¹) • n))
    rw [mul_inv_rev, map_mul, mul_smul]

/-- Involution on the coefficients becomes ordinary precomposition on the
contragredient, with no residual inverse. -/
theorem contragredient_asAlgebraHom_involution (θ : ℤ[D]) (f : N →+ New.QZ) :
    (contragredient (D := D) (N := N)).asAlgebraHom (groupRingInvolution ℤ D θ) f =
      dualPrecomp (moduleScalar θ) f := by
  induction θ using MonoidAlgebra.induction_on with
  | of g =>
      rw [show groupRingInvolution ℤ D (MonoidAlgebra.of ℤ D g) =
        MonoidAlgebra.of ℤ D g⁻¹ by
          simpa [MonoidAlgebra.of_apply] using
            (groupRingInvolution_single (R := ℤ) (G := D) g (1 : ℤ))]
      simp [contragredient, Representation.asAlgebraHom_of]
  | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy]
      ext n
      simp [dualPrecomp_apply, add_smul]
  | smul z x hx =>
      simp only [map_zsmul, LinearMap.smul_apply, hx]
      ext n
      simp [dualPrecomp_apply, smul_assoc]

#print axioms contragredient
#print axioms contragredient_asAlgebraHom_involution


@[simp] theorem contragredient_basis_smul (g : D) (f : (contragredient (D := D) (N := N)).asModule) :
    (MonoidAlgebra.of ℤ D g) • f = dualPrecomp (moduleScalar (MonoidAlgebra.of ℤ D g⁻¹)) f := by
  change (contragredient (D := D) (N := N)).asAlgebraHom (MonoidAlgebra.of ℤ D g) f = _
  rw [Representation.asAlgebraHom_of]
  rfl

/-- Away-from-two annihilation on the genuine contragredient module implies
away-from-two annihilation on the original integral minus quotient. -/
theorem one_tmul_eq_zero_of_contragredient
    [Finite N] (c : D) (hc : c * c = 1) (θ : ℤ[D])
    (h : ∀ f : (contragredient (D := D) (N := N)).asModule,
      (1 : A) ⊗ₜ[ℤ] (Submodule.Quotient.mk (groupRingInvolution ℤ D θ • f) :
        (contragredient (D := D) (N := N)).asModule ⧸
          normImage c (contragredient (D := D) (N := N)).asModule) = 0)
    (n : N) :
    (1 : A) ⊗ₜ[ℤ] (Submodule.Quotient.mk (θ • n) : N ⧸ normImage c N) = 0 := by
  have hcc : ∀ x : N, moduleScalar (MonoidAlgebra.of ℤ D c)
      (moduleScalar (MonoidAlgebra.of ℤ D c) x) = x := by
    intro x
    rw [moduleScalar_apply, moduleScalar_apply, ← mul_smul, ← map_mul, hc, map_one, one_smul]
  have hcomm : ∀ x : N, moduleScalar θ (moduleScalar (MonoidAlgebra.of ℤ D c) x) =
      moduleScalar (MonoidAlgebra.of ℤ D c) (moduleScalar θ x) := by
    intro x
    rw [moduleScalar_apply, moduleScalar_apply, moduleScalar_apply, moduleScalar_apply,
      ← mul_smul, ← mul_smul, mul_comm θ]
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_left hc
  let aV : (N →+ New.QZ) →ₗ[ℤ] (N →+ New.QZ) :=
    Algebra.lsmul ℤ ℤ (contragredient (D := D) (N := N)).asModule
      (groupRingInvolution ℤ D θ)
  let cV : (N →+ New.QZ) →ₗ[ℤ] (N →+ New.QZ) :=
    Algebra.lsmul ℤ ℤ (contragredient (D := D) (N := N)).asModule
      (MonoidAlgebra.of ℤ D c)
  have ha : ∀ f n, aV f n = f (moduleScalar θ n) := by
    intro f n
    change (contragredient (D := D) (N := N)).asAlgebraHom
      (groupRingInvolution ℤ D θ) f n = f (θ • n)
    rw [contragredient_asAlgebraHom_involution]
    rfl
  have hcV : ∀ f n, cV f n = f (moduleScalar (MonoidAlgebra.of ℤ D c) n) := by
    intro f n
    change (contragredient (D := D) (N := N)).asAlgebraHom
      (MonoidAlgebra.of ℤ D c) f n = f ((MonoidAlgebra.of ℤ D c) • n)
    rw [Representation.asAlgebraHom_of]
    change f ((MonoidAlgebra.of ℤ D c⁻¹) • n) = f ((MonoidAlgebra.of ℤ D c) • n)
    rw [hcinv]
  have hnorm : normRange cV = normImage c (contragredient (D := D) (N := N)).asModule := by
    exact normRange_moduleScalar_of_eq_normImage
      (N := (contragredient (D := D) (N := N)).asModule) c
  rw [← normRange_moduleScalar_of_eq_normImage (N := N) c]
  apply one_tmul_eq_zero_of_pontryagin_maps (moduleScalar θ)
    (moduleScalar (MonoidAlgebra.of ℤ D c)) aV cV hcc hcomm ha hcV
  intro f
  have hf := h f
  rw [hnorm]
  exact hf

#print axioms contragredient_basis_smul
#print axioms one_tmul_eq_zero_of_contragredient

#print axioms normRange_moduleScalar_of_eq_normImage
#print axioms one_tmul_eq_zero_of_groupRing_pontryagin

end DKSW.AwayTwo
