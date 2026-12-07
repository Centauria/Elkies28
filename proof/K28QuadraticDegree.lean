import K28QuadraticInfinity

open scoped NumberField Classical
open New NumberField IsDedekindDomain QuotientGroup

noncomputable section

namespace K28Backward

private lemma eq_half_of_sq_eq_one_of_ne_one {w : Multiplicative New.QZ}
    (hw : w ^ (2 : ℕ) = 1) (hw1 : w ≠ 1) :
    w = Multiplicative.ofAdd (New.QZ.ofZMod 2 1) := by
  have htwo : (2 : ℕ) • w.toAdd = 0 := by
    simpa [two_nsmul] using congrArg Multiplicative.toAdd hw
  obtain ⟨b, hb⟩ := New.QZ.exists_ofZMod (n := 2) htwo
  fin_cases b
  · have hw0 : w = 1 := by
      apply Multiplicative.toAdd.injective
      calc
        w.toAdd = (New.QZ.ofZMod 2) 0 := hb.symm
        _ = (1 : Multiplicative New.QZ).toAdd := by simp
    exact (hw1 hw0).elim
  · apply Multiplicative.toAdd.injective
    exact hb.symm

/-- A nontrivial quadratic character has kernel index exactly two. -/
lemma index_ker_eq_two {G : Type} [Group G] {κ : G →* Multiplicative New.QZ}
    (hκ2 : κ ^ (2 : ℕ) = 1) (hκ : κ ≠ 1) : κ.ker.index = 2 := by
  rw [Subgroup.index_ker]
  obtain ⟨y, hy⟩ : ∃ y, κ y ≠ 1 := by
    by_contra! hall
    apply hκ
    ext y
    exact hall y
  have hsq (z : κ.range) : (z : Multiplicative New.QZ) ^ (2 : ℕ) = 1 := by
    obtain ⟨x, hx⟩ := z.property
    rw [← hx]
    calc
      (κ x) ^ (2 : ℕ) = (κ ^ (2 : ℕ)) x := rfl
      _ = (1 : G →* Multiplicative New.QZ) x := by rw [hκ2]
      _ = 1 := rfl
  let r : κ.range := ⟨κ y, ⟨y, rfl⟩⟩
  have hr : (r : Multiplicative New.QZ) ≠ 1 := hy
  refine (Nat.card_eq_two_iff).2 ⟨1, r, ?_, ?_⟩
  · intro heq
    exact hr (congrArg Subtype.val heq).symm
  · apply Set.eq_univ_of_forall
    intro z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hz : (z : Multiplicative New.QZ) = 1
    · exact Or.inl (by apply Subtype.ext; exact hz)
    · have hzh := eq_half_of_sq_eq_one_of_ne_one (hsq z) hz
      have hrh := eq_half_of_sq_eq_one_of_ne_one (hsq r) hr
      exact Or.inr (Subtype.ext (hzh.trans hrh.symm))

/-- The open subgroup cut out by a class character. -/
noncomputable abbrev classQuadraticU {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) : OpenSubgroup Gal(New.Ω/K) :=
  ⟨New.QZChar.ker (galoisQZOfClassCharacter κ),
    New.QZChar.isOpen_ker (galoisQZOfClassCharacter κ)⟩

/-- Its fixed field. -/
noncomputable abbrev classQuadraticH {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) : Type :=
  New.fixedFieldOf (classQuadraticU κ).toSubgroup

/-- The fixed field of a nonprincipal quadratic ideal-class character is quadratic. -/
lemma finrank_classQuadraticH {K : Type} [Field K] [EmbeddedNumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ}
    (hκ2 : κ ^ (2 : ℕ) = 1) (hκ : κ ≠ 1) :
    Module.finrank K (classQuadraticH κ) = 2 := by
  let ξ := galoisQZOfClassCharacter κ
  have hker : ((New.QZChar.abelianLift ξ).comp (New.artinMap Gal(New.Ω/K))).ker =
      (classTheta κ).ker := by
    ext a
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.artinMap Gal(New.Ω/K) a)
    have hval := galoisQZOfClassCharacter_apply κ a g hg.symm
    change New.QZChar.abelianLift ξ (New.artinMap Gal(New.Ω/K) a) = 1 ↔ classTheta κ a = 1
    rw [← hg, New.QZChar.abelianLift_mk]
    change Multiplicative.ofAdd ((ξ : Gal(New.Ω/K) → New.QZ) g) = 1 ↔ classTheta κ a = 1
    rw [hval]
    rfl
  have hmain := New.index_ker_abelianLift_comp_artinMap
    (Γ := Gal(New.Ω/K)) (χ := ξ) (L := classQuadraticH κ)
  calc
    Module.finrank K (classQuadraticH κ) =
        ((New.QZChar.abelianLift ξ).comp (New.artinMap Gal(New.Ω/K))).ker.index := hmain.symm
    _ = (classTheta κ).ker.index := congrArg Subgroup.index hker
    _ = κ.ker.index := by
      change (κ.ker.comap (ideleClassHom K)).index = κ.ker.index
      exact Subgroup.index_comap_of_surjective _ (ideleClassHom_surjective K)
    _ = 2 := index_ker_eq_two hκ2 hκ

/-- A character quotient is commutative, with no separate abelian hypothesis needed. -/
instance classQuadraticU_isMulCommutative {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) :
    IsMulCommutative (Gal(New.Ω/K) ⧸ (classQuadraticU κ).toSubgroup) := by
  apply Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
  rw [_root_.commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x, y, rfl⟩
  change New.QZChar.toHom (galoisQZOfClassCharacter κ) (x * y * x⁻¹ * y⁻¹) = 1
  simp [mul_comm, mul_left_comm, mul_assoc]

#check @finrank_classQuadraticH
end K28Backward
