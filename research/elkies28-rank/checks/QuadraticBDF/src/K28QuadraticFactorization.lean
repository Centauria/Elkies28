import K28QuadraticDegree

open scoped NumberField Classical Pointwise
open New NumberField IsDedekindDomain QuotientGroup Complex Filter Finset Real Set Topology

noncomputable section

namespace K28Backward

/-- Every quadratic fixed field produced by the backward class dictionary is totally real
whenever its base is totally real. -/
lemma isTotallyReal_classQuadraticH {K : Type} [Field K] [EmbeddedNumberField K]
    [NumberField.IsTotallyReal K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) :
    NumberField.IsTotallyReal (classQuadraticH κ) := by
  letI : IsUnramifiedAtInfinitePlaces K (classQuadraticH κ) :=
    New.isUnramifiedAtInfinitePlaces_of_mem_ker (χ := galoisQZOfClassCharacter κ)
      (fun c hc ↦ (New.QZChar.mem_ker_iff _).2
        (galoisQZOfClassCharacter_complexConj κ hc))
  exact ⟨fun w ↦ (InfinitePlace.isUnramified_iff.1 (InfinitePlace.isUnramified (k := K) w)).resolve_right
    (InfinitePlace.not_isComplex_iff_isReal.2 (NumberField.IsTotallyReal.isReal _))⟩

/-- A finite abelian group of order two has exactly one nonprincipal
`Multiplicative QZ`-valued character. -/
lemma nonprincipal_characters_eq_singleton {G : Type*} [CommGroup G] [Fintype G]
    (hG : Fintype.card G = 2) (ψ : G →* Multiplicative New.QZ) (hψ : ψ ≠ 1) :
    let _ : Fintype (G →* Multiplicative New.QZ) := Fintype.ofFinite _
    (Finset.univ.filter (fun η : G →* Multiplicative New.QZ ↦ η ≠ 1)) = {ψ} := by
  intro hHom
  letI : Fintype (G →* Multiplicative New.QZ) := hHom
  have hcard : Fintype.card (G →* Multiplicative New.QZ) = 2 := by
    rw [New.card_hom_mulQZ G]
    exact hG
  have hcardNat : Nat.card (G →* Multiplicative New.QZ) = 2 := by
    rw [Nat.card_eq_fintype_card]
    exact hcard
  obtain ⟨η₀, hη₀, hunique⟩ := (Nat.card_eq_two_iff' (1 : G →* Multiplicative New.QZ)).1 hcardNat
  ext η
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hη
    exact (hunique η hη).trans (hunique ψ hψ).symm
  · intro hη
    rw [hη]
    exact hψ

/-- Existence of the nonprincipal character in order two. -/
lemma exists_nonprincipal_character {G : Type*} [CommGroup G] [Fintype G]
    (hG : Fintype.card G = 2) :
    ∃ ψ : G →* Multiplicative New.QZ, ψ ≠ 1 := by
  classical
  letI : Fintype (G →* Multiplicative New.QZ) := Fintype.ofFinite _
  have hcard : Fintype.card (G →* Multiplicative New.QZ) = 2 := by
    rw [New.card_hom_mulQZ G]
    exact hG
  have hc : (Finset.univ.filter (fun η : G →* Multiplicative New.QZ ↦ η ≠ 1)).card = 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcard]
  have hcpos : 0 < (Finset.univ.filter (fun η : G →* Multiplicative New.QZ ↦ η ≠ 1)).card := by
    omega
  obtain ⟨ψ, hψ⟩ := Finset.card_pos.mp hcpos
  exact ⟨ψ, (Finset.mem_filter.1 hψ).2⟩

/-- The general abelian factorization specialized to a genuine degree-two extension. -/
theorem quadratic_artin_factorization {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H New.Ω] [IsGalois F H]
    (U : OpenSubgroup Gal(New.Ω/F)) [U.toSubgroup.Normal]
    [IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω/F) ⧸ U.toSubgroup)]
    (hdeg : Module.finrank F H = 2) :
    let _ : Finite (Gal(New.Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω/F) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    ∃ ψ : (Gal(New.Ω/F) ⧸ U.toSubgroup) →* Multiplicative New.QZ, ψ ≠ 1 ∧
      ∀ s : ℂ, 1 < s.re →
        NumberField.dedekindZeta H s = NumberField.dedekindZeta F s *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) s := by
  intro hFinG hFintypeHom
  let G := Gal(New.Ω/F) ⧸ U.toSubgroup
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  let : Fintype G := Fintype.ofFinite G
  have hcard_G : Nat.card G = Module.finrank F H := by
    change U.toSubgroup.index = Module.finrank F H
    exact (New.eq_fixingSubgroup_of_isProGalois (Γ := Gal(New.Ω/F)) (K := F)
      (L := H) (V := U.toSubgroup)).2
  have hcard : Fintype.card G = 2 := by
    rw [← Nat.card_eq_fintype_card, hcard_G]
    exact hdeg
  obtain ⟨ψ, hψ⟩ := exists_nonprincipal_character hcard
  refine ⟨ψ, hψ, fun s hs ↦ ?_⟩
  have hfactor := New.dedekindZeta_eq_mul_prod_artinHeckeL (F := F) (H := H) U s hs
  rw [nonprincipal_characters_eq_singleton hcard ψ hψ] at hfactor
  simpa using hfactor

section ActualK28

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- Actual K28 instantiation: a nonprincipal quadratic class character gives a genuine
quadratic extension and its single Artin–Hecke factor. -/
theorem k28_quadratic_artin_factorization
    {κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ}
    (hκ2 : κ ^ (2 : ℕ) = 1) (hκ : κ ≠ 1) :
    let _ : Finite (Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup) :=
      (classQuadraticU κ).toSubgroup.quotient_finite_of_isOpen (classQuadraticU κ).isOpen'
    let _ : Fintype ((Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup) →*
      Multiplicative New.QZ) := Fintype.ofFinite _
    ∃ ψ : (Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup) →*
      Multiplicative New.QZ, ψ ≠ 1 ∧ ∀ s : ℂ, 1 < s.re →
        NumberField.dedekindZeta (classQuadraticH κ) s = NumberField.dedekindZeta K28Cubic.K s *
          New.QZChar.artinHeckeL (New.pullbackQZChar (classQuadraticU κ) ψ) s := by
  exact quadratic_artin_factorization (classQuadraticU κ) (finrank_classQuadraticH hκ2 hκ)

/-- The extension used above is genuinely totally real over the actual totally real K28. -/
theorem k28_isTotallyReal_classQuadraticH
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) :
    NumberField.IsTotallyReal (classQuadraticH κ) :=
  isTotallyReal_classQuadraticH κ

#check @k28_quadratic_artin_factorization
#check @k28_isTotallyReal_classQuadraticH

end ActualK28

#check @quadratic_artin_factorization
#check @isTotallyReal_classQuadraticH

end K28Backward
