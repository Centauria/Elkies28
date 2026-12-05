import K28QuadraticFrobenius
import QuadraticLandauBridge

open scoped NumberField Classical
open New NumberField

noncomputable section

namespace K28Backward

section ActualK28

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- The pole-removed Dedekind zeta function of the quadratic field constructed from
an ideal-class character of the actual K28 cubic field is nonzero in the proved
Cureton--Thorner zero-free half-plane.  This is unconditional and does not use the
external totally-real ERH axioms. -/
theorem k28_classQuadraticH_poleRemovedZeta_ne_zero_of_re_gt
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ)
    {s : ℂ} (hs : 31 / 32 < s.re) :
    ElkiesAnalyticInterface.P (classQuadraticH κ) s ≠ 0 := by
  exact New.entireRayHeckeL_ne_zero_of_re_gt (classQuadraticH κ)
    (by simp) (New.normRayClassChar (classQuadraticH κ)
      (1 : DirichletCharacter ℂ 1)) hs

/-- The actual K28 quadratic factorization, analytically continued to an identity of
entire pole-removed functions on all of `ℂ`.  The open subgroup and the unique
nonprincipal quotient character are exactly those constructed from `κ`. -/
theorem k28_classQuadraticH_poleRemovedZeta_factorization
    {κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ}
    (hκ2 : κ ^ (2 : ℕ) = 1) (hκ : κ ≠ 1) :
    let _ : Finite (Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup) :=
      (classQuadraticU κ).toSubgroup.quotient_finite_of_isOpen (classQuadraticU κ).isOpen'
    let _ : Fintype ((Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup) →*
      Multiplicative New.QZ) := Fintype.ofFinite _
    ∀ s : ℂ,
      ElkiesAnalyticInterface.P (classQuadraticH κ) s =
        ElkiesAnalyticInterface.P K28Cubic.K s *
          New.QZChar.artinHeckeL (galoisQZOfClassCharacter κ) s := by
  intro hFinG hFintypeHom s
  let G := Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup
  let : CommGroup G := { (inferInstance : Group G) with
    mul_comm := IsMulCommutative.is_comm.comm }
  let : Fintype G := Fintype.ofFinite G
  have hcard_G : Nat.card G = Module.finrank K28Cubic.K (classQuadraticH κ) := by
    change (classQuadraticU κ).toSubgroup.index =
      Module.finrank K28Cubic.K (classQuadraticH κ)
    exact (New.eq_fixingSubgroup_of_isProGalois (Γ := Gal(New.Ω/K28Cubic.K))
      (K := K28Cubic.K) (L := classQuadraticH κ)
      (V := (classQuadraticU κ).toSubgroup)).2
  have hcard : Fintype.card G = 2 := by
    rw [← Nat.card_eq_fintype_card, hcard_G, finrank_classQuadraticH hκ2 hκ]
  have hfactor := ElkiesQuadraticLandauBridge.P_eq_P_mul_prod_artinHeckeL
    (classQuadraticU κ) s
  rw [nonprincipal_characters_eq_singleton hcard (quotientClassCharacter κ)
    (quotientClassCharacter_ne_one hκ)] at hfactor
  simpa only [Finset.prod_singleton, pullback_quotientClassCharacter κ] using hfactor

/-- The Artin--Hecke continuation attached to an arbitrary ideal-class character
of the actual K28 cubic field is nonzero on `Re s > 31 / 32`. -/
theorem k28_classCharacter_artinHeckeL_ne_zero_of_re_gt
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ)
    {s : ℂ} (hs : 31 / 32 < s.re) :
    New.QZChar.artinHeckeL (galoisQZOfClassCharacter κ) s ≠ 0 := by
  exact New.QZChar.artinHeckeL_ne_zero_of_re_gt _ hs

/-- The original nonprincipal modulus-one K28 ray-class character constructed by the
backward dictionary is nonzero on `Re s > 31 / 32`.  The conclusion retains the exact
prime evaluations in the input ideal-class character and the identification of its
entire continuation with the Artin--Hecke continuation. -/
theorem k28_ray_class_nonvanishing_of_re_gt
    {κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ}
    (hκ2 : κ ^ (2 : ℕ) = 1) (hκ : κ ≠ 1) :
    ∃ (m : Ideal (𝓞 K28Cubic.K)) (_ : m ≠ ⊥)
      (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m),
      m = ⊤ ∧ ¬ χ.IsPrincipal ∧
      (∀ v : New.FinPlace K28Cubic.K,
        χ v.asIdeal = (New.qzToComplex (κ v.classGroupMk) : ℂ)) ∧
      New.entireRayHeckeL K28Cubic.K χ =
        New.QZChar.artinHeckeL (galoisQZOfClassCharacter κ) ∧
      ∀ {s : ℂ}, 31 / 32 < s.re → New.entireRayHeckeL K28Cubic.K χ s ≠ 0 := by
  obtain ⟨m, hm, χ, htop, hnonprincipal, hprime, hL⟩ :=
    k28_ray_class_dictionary hκ2 hκ
  refine ⟨m, hm, χ, htop, hnonprincipal, hprime, hL, ?_⟩
  intro s hs
  rw [hL]
  exact k28_classCharacter_artinHeckeL_ne_zero_of_re_gt κ hs

#check @k28_classQuadraticH_poleRemovedZeta_ne_zero_of_re_gt
#check @k28_classQuadraticH_poleRemovedZeta_factorization
#check @k28_classCharacter_artinHeckeL_ne_zero_of_re_gt
#check @k28_ray_class_nonvanishing_of_re_gt

#print axioms k28_classQuadraticH_poleRemovedZeta_ne_zero_of_re_gt
#print axioms k28_classQuadraticH_poleRemovedZeta_factorization
#print axioms k28_classCharacter_artinHeckeL_ne_zero_of_re_gt
#print axioms k28_ray_class_nonvanishing_of_re_gt

end ActualK28
end K28Backward
