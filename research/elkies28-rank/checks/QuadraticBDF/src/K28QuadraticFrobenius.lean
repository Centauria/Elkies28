import K28QuadraticFactorization
import Lib.ClassField.Global.Chebotarev

open scoped NumberField Classical Pointwise
open New NumberField IsDedekindDomain QuotientGroup Complex Filter Finset Real Set Topology

noncomputable section

namespace K28Backward

/-- The unique quotient character induced by the backward Galois character. -/
noncomputable def quotientClassCharacter {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) :
    (Gal(New.Ω/K) ⧸ (classQuadraticU κ).toSubgroup) →* Multiplicative New.QZ :=
  QuotientGroup.kerLift (New.QZChar.toHom (galoisQZOfClassCharacter κ))

lemma pullback_quotientClassCharacter {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) :
    New.pullbackQZChar (classQuadraticU κ) (quotientClassCharacter κ) =
      galoisQZOfClassCharacter κ := by
  ext g
  exact QuotientGroup.kerLift_mk (New.QZChar.toHom (galoisQZOfClassCharacter κ)) g

lemma quotientClassCharacter_ne_one {K : Type} [Field K] [EmbeddedNumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ} (hκ : κ ≠ 1) :
    quotientClassCharacter κ ≠ 1 := by
  intro h
  apply galoisQZOfClassCharacter_ne_zero hκ
  rw [← pullback_quotientClassCharacter κ]
  exact (New.pullbackQZChar_eq_zero_iff (classQuadraticU κ) (quotientClassCharacter κ)).2 h

/-- At every finite prime, CFT's geometric-Frobenius convention gives exactly the original
quadratic class character at that prime. The local uniformizer-to-inverse-Frobenius step is
explicit; the inverse disappears by quadraticity. -/
lemma artinHeckeChar_prime_eq_classCharacter {K : Type} [Field K] [EmbeddedNumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ} (hκ2 : κ ^ (2 : ℕ) = 1)
    (v : New.FinPlace K) :
    New.QZChar.artinHeckeChar (galoisQZOfClassCharacter κ) v.asIdeal =
      (New.qzToComplex (κ v.classGroupMk) : ℂ) := by
  obtain ⟨φ, hφ, hlocal⟩ := v.isPlaceOver_placeOver.exists_isFrob_localArtin_eq_inv
    (Γ := Gal(New.Ω/K)) (v_uniformizer v)
  rw [New.QZChar.artinHeckeChar_prime_of_unramified
    (galoisQZOfClassCharacter κ) (galoisQZOfClassCharacter_inertia κ v) hφ]
  have hsym : New.artinMap Gal(New.Ω/K) (New.locIdele v (New.uniformizer v)) =
      ((φ⁻¹ : Gal(New.Ω/K)) : TopologicalAbelianization Gal(New.Ω/K)) := by
    rw [New.artinMap_locIdele]
    exact v.isPlaceOver_placeOver.artinAt_eq_of_localArtin_eq hlocal
  have heval := galoisHomOfClassCharacter_apply κ (New.locIdele v (New.uniformizer v)) φ⁻¹ hsym
  change _ = κ (ideleClassHom K (New.locIdele v (New.uniformizer v))) at heval
  rw [ideleClassHom_uniformizer] at heval
  have hinv : (galoisHomOfClassCharacter κ φ)⁻¹ = κ v.classGroupMk := by
    simpa using heval
  have hsquare : κ v.classGroupMk * κ v.classGroupMk = 1 := by
    calc
      κ v.classGroupMk * κ v.classGroupMk = (κ v.classGroupMk) ^ (2 : ℕ) := (pow_two _).symm
      _ = (κ ^ (2 : ℕ)) v.classGroupMk := by rw [MonoidHom.pow_apply]
      _ = (1 : ClassGroup (𝓞 K) →* Multiplicative New.QZ) v.classGroupMk := by rw [hκ2]
      _ = 1 := rfl
  have hval : galoisHomOfClassCharacter κ φ = κ v.classGroupMk := by
    apply mul_right_cancel (b := κ v.classGroupMk)
    calc
      galoisHomOfClassCharacter κ φ * κ v.classGroupMk = 1 := by
        rw [← hinv, mul_inv_cancel]
      _ = κ v.classGroupMk * κ v.classGroupMk := hsquare.symm
  exact congrArg (fun z : Multiplicative New.QZ ↦ (New.qzToComplex z : ℂ)) hval

/-- The CFT-selected ray-class modulus is exactly `⊤`, since every inertia group is killed. -/
lemma rayClass_modulus_eq_top {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) :
    (New.QZChar.exists_rayClassChar (galoisQZOfClassCharacter κ)).choose = ⊤ := by
  let ξ := galoisQZOfClassCharacter κ
  let m := (New.QZChar.exists_rayClassChar ξ).choose
  have hspec := (New.QZChar.exists_rayClassChar ξ).choose_spec
  have hm_ne : m ≠ ⊥ := hspec.1
  change m = ⊤
  by_contra hne
  obtain ⟨P, hPmax, hmP⟩ := Ideal.exists_le_maximal m hne
  have hP_ne : P ≠ ⊥ := by
    intro hP0
    exact hm_ne (le_bot_iff.1 (hP0 ▸ hmP))
  let v : New.FinPlace K := ⟨P, hPmax.isPrime, hP_ne⟩
  have htop := (hspec.2.choose_spec.1 v).2 (galoisQZOfClassCharacter_inertia κ v)
  have hsup : v.asIdeal ⊔ m = v.asIdeal := sup_eq_left.2 hmP
  rw [hsup] at htop
  exact v.isPrime.ne_top htop

lemma rayClass_nonprincipal {K : Type} [Field K] [EmbeddedNumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ} (hκ : κ ≠ 1) :
    ¬ ((New.QZChar.exists_rayClassChar (galoisQZOfClassCharacter κ)).choose_spec.2.choose).IsPrincipal := by
  intro hp
  exact galoisQZOfClassCharacter_ne_zero hκ
    ((New.QZChar.exists_rayClassChar (galoisQZOfClassCharacter κ)).choose_spec.2.choose_spec.2.2.1 hp)

section ActualK28

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- Refined actual K28 quadratic factorization: the unique factor is exactly the backward
character of the input ideal-class character. -/
theorem k28_refined_quadratic_factorization
    {κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ}
    (hκ2 : κ ^ (2 : ℕ) = 1) (hκ : κ ≠ 1) :
    let _ : Finite (Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup) :=
      (classQuadraticU κ).toSubgroup.quotient_finite_of_isOpen (classQuadraticU κ).isOpen'
    let _ : Fintype ((Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup) →*
      Multiplicative New.QZ) := Fintype.ofFinite _
    ∃ ψ : (Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup) →*
      Multiplicative New.QZ, ψ ≠ 1 ∧
      New.pullbackQZChar (classQuadraticU κ) ψ = galoisQZOfClassCharacter κ ∧
      ∀ s : ℂ, 1 < s.re →
        NumberField.dedekindZeta (classQuadraticH κ) s = NumberField.dedekindZeta K28Cubic.K s *
          New.QZChar.artinHeckeL (galoisQZOfClassCharacter κ) s := by
  intro hFinG hFintypeHom
  obtain ⟨ψ, hψ, hfactor⟩ := quadratic_artin_factorization (classQuadraticU κ)
    (finrank_classQuadraticH hκ2 hκ)
  let G := Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  let : Fintype G := Fintype.ofFinite G
  have hcard_G : Nat.card G = Module.finrank K28Cubic.K (classQuadraticH κ) := by
    change (classQuadraticU κ).toSubgroup.index = Module.finrank K28Cubic.K (classQuadraticH κ)
    exact (New.eq_fixingSubgroup_of_isProGalois (Γ := Gal(New.Ω/K28Cubic.K))
      (K := K28Cubic.K) (L := classQuadraticH κ) (V := (classQuadraticU κ).toSubgroup)).2
  have hcard : Fintype.card G = 2 := by
    rw [← Nat.card_eq_fintype_card, hcard_G, finrank_classQuadraticH hκ2 hκ]
  have hmem : quotientClassCharacter κ ∈ Finset.univ.filter
      (fun η : G →* Multiplicative New.QZ ↦ η ≠ 1) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, quotientClassCharacter_ne_one hκ⟩
  rw [nonprincipal_characters_eq_singleton hcard ψ hψ] at hmem
  have heq : quotientClassCharacter κ = ψ := by simpa using hmem
  refine ⟨quotientClassCharacter κ, quotientClassCharacter_ne_one hκ,
    pullback_quotientClassCharacter κ, fun s hs ↦ ?_⟩
  have hfactor' := hfactor s hs
  rw [← heq] at hfactor'
  simpa only [pullback_quotientClassCharacter κ] using hfactor'

/-- Complete actual K28 backward ray dictionary: modulus one, nonprincipal character, and
prime-value identification with the input class character. -/
theorem k28_ray_class_dictionary
    {κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ}
    (hκ2 : κ ^ (2 : ℕ) = 1) (hκ : κ ≠ 1) :
    ∃ (m : Ideal (𝓞 K28Cubic.K)) (_ : m ≠ ⊥)
      (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m),
      m = ⊤ ∧ ¬ χ.IsPrincipal ∧
      (∀ v : New.FinPlace K28Cubic.K,
        χ v.asIdeal = (New.qzToComplex (κ v.classGroupMk) : ℂ)) ∧
      New.entireRayHeckeL K28Cubic.K χ = New.QZChar.artinHeckeL (galoisQZOfClassCharacter κ) := by
  let ξ := galoisQZOfClassCharacter κ
  let m := (New.QZChar.exists_rayClassChar ξ).choose
  let χ := (New.QZChar.exists_rayClassChar ξ).choose_spec.2.choose
  have hm : m ≠ ⊥ := (New.QZChar.exists_rayClassChar ξ).choose_spec.1
  refine ⟨m, hm, χ, rayClass_modulus_eq_top κ, rayClass_nonprincipal hκ, ?_, rfl⟩
  intro v
  exact artinHeckeChar_prime_eq_classCharacter hκ2 v

#check @k28_refined_quadratic_factorization
#check @k28_ray_class_dictionary

end ActualK28

#check @artinHeckeChar_prime_eq_classCharacter
#check @rayClass_modulus_eq_top

end K28Backward
