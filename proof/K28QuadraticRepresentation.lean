import K28QuadraticDegree
import K28KummerArtinBridge
import K28Audit.AxiomCheck

open scoped NumberField Classical
open New NumberField IsDedekindDomain QuotientGroup IntermediateField Module

noncomputable section

namespace K28Backward

set_option maxHeartbeats 1000000

/-- The nonzero value of a quadratic `ℚ/ℤ`-valued character is the unique
class of order two. -/
private lemma qz_eq_zero_or_ofZMod_two_one {x : New.QZ}
    (hx : (2 : ℕ) • x = 0) : x = 0 ∨ x = New.QZ.ofZMod 2 1 := by
  obtain ⟨b, hb⟩ := New.QZ.exists_ofZMod (n := 2) hx
  fin_cases b
  · exact Or.inl (hb.symm.trans (map_zero (New.QZ.ofZMod 2)))
  · exact Or.inr hb.symm

/-- A nontrivial quadratic ideal-class character has a unit Kummer radical
whose simple extension is its prescribed quadratic fixed field. -/
theorem exists_kummer_radical_of_nontrivial
    {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ)
    (hκ2 : κ ^ (2 : ℕ) = 1) (hκ : κ ≠ 1) :
    ∃ (α : classQuadraticH κ) (a : Kˣ),
      α ^ (2 : ℕ) = algebraMap K (classQuadraticH κ) a.val ∧ K⟮α⟯ = ⊤ := by
  letI := classQuadraticU_isMulCommutative κ
  letI : IsGalois K (classQuadraticH κ) := inferInstance
  letI : FiniteDimensional K (classQuadraticH κ) := inferInstance
  have hrank : Module.finrank K (classQuadraticH κ) = 2 :=
    finrank_classQuadraticH hκ2 hκ
  letI : IsCyclic Gal(classQuadraticH κ/K) :=
    isCyclic_of_prime_card
      ((IsGalois.card_aut_eq_finrank K (classQuadraticH κ)).trans hrank)
  have hpr : (primitiveRoots (Module.finrank K (classQuadraticH κ)) K).Nonempty := by
    rw [hrank]
    exact ⟨-1, (mem_primitiveRoots (k := 2) (by norm_num)).2
      (IsPrimitiveRoot.neg_one 0 (by norm_num))⟩
  obtain ⟨α, ⟨a, ha⟩, hαtop⟩ :=
    exists_root_adjoin_eq_top_of_isCyclic K (classQuadraticH κ) hpr
  have ha0 : a ≠ 0 := by
    intro ha0
    have hαsq : α ^ (2 : ℕ) = 0 := by
      calc
        α ^ (2 : ℕ) = α ^ (Module.finrank K (classQuadraticH κ)) := by rw [hrank]
        _ = algebraMap K (classQuadraticH κ) a := ha.symm
        _ = 0 := by rw [ha0, map_zero]
    have hα0 : α = 0 := (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hαsq
    have hbot : (⊥ : IntermediateField K (classQuadraticH κ)) = ⊤ := by
      have htop := hαtop
      rw [hα0, IntermediateField.adjoin_zero] at htop
      exact htop
    have hrank1 : Module.finrank K (classQuadraticH κ) = 1 :=
      IntermediateField.bot_eq_top_iff_finrank_eq_one.mp hbot
    omega
  refine ⟨α, Units.mk0 a ha0, ?_, hαtop⟩
  simpa [hrank] using ha.symm

/-- The ordinary quadratic class character and the Kummer sign character of
its radical agree on the whole absolute Galois group. -/
theorem galoisQZOfClassCharacter_eq_quadQZChar
    {K : Type} [Field K] [EmbeddedNumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ} (hκ2 : κ ^ (2 : ℕ) = 1)
    {α : classQuadraticH κ} {a : Kˣ}
    (hα : α ^ (2 : ℕ) = algebraMap K (classQuadraticH κ) a.val)
    (hαtop : K⟮α⟯ = ⊤) :
    galoisQZOfClassCharacter κ = New.quadQZChar a := by
  classical
  let L : IntermediateField K New.Ω :=
    New.fixedFieldOf (classQuadraticU κ).toSubgroup
  have hroot : (α : New.Ω) ^ (2 : ℕ) = algebraMap K New.Ω a.val := by
    exact congrArg Subtype.val hα
  ext g
  have hfix_iff : g • (α : New.Ω) = (α : New.Ω) ↔
      g ∈ New.QZChar.ker (galoisQZOfClassCharacter κ) := by
    constructor
    · intro hfix
      have hrestrict : AlgEquiv.restrictNormal g L = 1 := by
        apply AlgEquiv.ext
        intro y
        have hy : y ∈ K⟮α⟯ := by rw [hαtop]; exact IntermediateField.mem_top
        exact IntermediateField.adjoin_induction K
          (motive := fun y _ ↦ AlgEquiv.restrictNormal g L y = y)
          (fun y hy ↦ by
            rw [Set.mem_singleton_iff.mp hy]
            apply Subtype.ext
            simpa only [AlgEquiv.restrictNormal_apply, AlgEquiv.smul_def] using hfix)
          (fun y ↦ (AlgEquiv.restrictNormal g L).commutes y)
          (fun x y hx hy ihx ihy ↦ by simp only [map_add, ihx, ihy])
          (fun x hx ih ↦ by simp only [map_inv₀, ih])
          (fun x y hx hy ihx ihy ↦ by simp only [map_mul, ihx, ihy]) hy
      have hfixall := (AlgEquiv.restrictNormal_eq_one_iff L g).mp hrestrict
      have hgfix : g ∈ fixingSubgroup Gal(New.Ω/K) (L : Set New.Ω) :=
        (_root_.mem_fixingSubgroup_iff Gal(New.Ω/K)).2 hfixall
      have hgU : g ∈ (classQuadraticU κ).toSubgroup := by
        rwa [New.fixingSubgroup_fixedFieldOf] at hgfix
      exact hgU
    · intro hg
      exact α.property ⟨g, hg⟩
  rw [New.quadQZChar_apply_of_sq_eq hroot g]
  by_cases hfix : g • (α : New.Ω) = (α : New.Ω)
  · rw [if_pos hfix]
    exact (New.QZChar.mem_ker_iff _).1 (hfix_iff.1 hfix)
  · rw [if_neg hfix]
    have hne : (galoisQZOfClassCharacter κ : Gal(New.Ω/K) → New.QZ) g ≠ 0 := by
      intro hzero
      exact hfix (hfix_iff.2 ((New.QZChar.mem_ker_iff _).2 hzero))
    have htwo : (2 : ℕ) •
        (galoisQZOfClassCharacter κ : Gal(New.Ω/K) → New.QZ) g = 0 := by
      exact congrFun (congrArg Subtype.val (galoisQZOfClassCharacter_sq hκ2)) g
    obtain hzero | hhalf := qz_eq_zero_or_ofZMod_two_one htwo
    · exact (hne hzero).elim
    · exact hhalf

#check @qz_eq_zero_or_ofZMod_two_one
#check @exists_kummer_radical_of_nontrivial
#check @galoisQZOfClassCharacter_eq_quadQZChar
assert_axioms_only qz_eq_zero_or_ofZMod_two_one
assert_axioms_only K28Backward.exists_kummer_radical_of_nontrivial
assert_axioms_only K28Backward.galoisQZOfClassCharacter_eq_quadQZChar

end K28Backward
