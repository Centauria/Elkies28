import Lib.ClassField.Global.GlobalClassFormation
import Lib.ClassField.Global.ExistenceTheorem
import Lib.ClassField.Global.RayClassGroup
import Lib.Analytic.AbelianDedekindZeta
import TotalRealK28
import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup

open scoped NumberField Classical
open New NumberField IsDedekindDomain QuotientGroup

noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace K28Backward

/-- The divisor-class homomorphism used for the backward class-field dictionary. -/
noncomputable def ideleClassHom (K : Type) [Field K] [NumberField K] :
    (New.𝔸f K)ˣ →* ClassGroup (𝓞 K) :=
  (ClassGroup.mk K).comp (New.exists_idele_divisor_hom (K := K)).choose

lemma ideleClassHom_ker (K : Type) [Field K] [NumberField K] :
    (ideleClassHom K).ker = New.principalIdele.range ⊔ New.idelesUnitOff ∅ := by
  let d := (New.exists_idele_divisor_hom (K := K)).choose
  have hd_ker := (New.exists_idele_divisor_hom (K := K)).choose_spec.2.1
  have hd_principal := (New.exists_idele_divisor_hom (K := K)).choose_spec.2.2.2
  have hmk (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
      (ClassGroup.mk K) I = 1 ↔ I ∈ (toPrincipalIdeal (𝓞 K) K).range := by
    rw [← (ClassGroup.equiv K).map_eq_one_iff, ClassGroup.equiv_mk]
    simpa [FractionalIdeal.canonicalEquiv_self] using
      (QuotientGroup.eq_one_iff (N := (toPrincipalIdeal (𝓞 K) K).range) I)
  ext a
  change (ClassGroup.mk K) (d a) = 1 ↔ a ∈ _
  rw [hmk, Subgroup.mem_sup]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨New.principalIdele x, ⟨x, rfl⟩,
      (New.principalIdele x)⁻¹ * a, ?_, by group⟩
    rw [← hd_ker, MonoidHom.mem_ker, map_mul, map_inv, hd_principal, hx, inv_mul_cancel]
  · rintro ⟨_, ⟨x, rfl⟩, u, hu, rfl⟩
    refine ⟨x, ?_⟩
    rw [map_mul, hd_principal]
    have hdu : d u = 1 := by
      rw [← MonoidHom.mem_ker, hd_ker]
      exact hu
    rw [hdu, mul_one]

lemma ideleClassHom_uniformizer (K : Type) [Field K] [NumberField K]
    (v : New.FinPlace K) :
    ideleClassHom K (New.locIdele v (New.uniformizer v)) = v.classGroupMk := by
  simp [ideleClassHom, (New.exists_idele_divisor_hom (K := K)).choose_spec.2.2.1 v,
    IsDedekindDomain.HeightOneSpectrum.classGroupMk]

lemma ideleClassHom_surjective (K : Type) [Field K] [NumberField K] :
    Function.Surjective (ideleClassHom K) := by
  intro C
  obtain ⟨q, hq⟩ := (New.ideleRayClassGroupEmptyEmptyEquivClassGroup (K := K)).surjective C
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨a, ?_⟩
  exact hq

/-- Finite-idele character attached to an ideal-class character. -/
noncomputable def classTheta {K : Type} [Field K] [NumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) : (New.𝔸f K)ˣ →* Multiplicative New.QZ :=
  κ.comp (ideleClassHom K)

lemma classTheta_principal {K : Type} [Field K] [NumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) (x : Kˣ) :
    classTheta κ (New.principalIdele x) = 1 := by
  have hmem : New.principalIdele x ∈ (ideleClassHom K).ker := by
    rw [ideleClassHom_ker]
    exact Subgroup.mem_sup_left ⟨x, rfl⟩
  change κ (ideleClassHom K (New.principalIdele x)) = 1
  rw [show ideleClassHom K (New.principalIdele x) = 1 from MonoidHom.mem_ker.1 hmem, map_one]

lemma classTheta_continuous {K : Type} [Field K] [NumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) : Continuous (classTheta κ) := by
  apply Continuous.of_isOpen_ker
  let H : Subgroup (New.𝔸f K)ˣ := New.principalIdele.range ⊔ New.idelesUnitOff ∅
  have hHopen : H.IsOpen := Subgroup.isOpen_mono
    (show New.idelesUnitOff (∅ : Set (New.FinPlace K)) ≤ H from le_sup_right)
    (New.isOpen_idelesUnitOff ∅)
  apply Subgroup.isOpen_mono (H₁ := H) (H₂ := (classTheta κ).ker) _ hHopen
  change (New.principalIdele.range ⊔ New.idelesUnitOff ∅) ≤ (classTheta κ).ker
  rw [← ideleClassHom_ker]
  intro a ha
  change κ (ideleClassHom K a) = 1
  rw [show ideleClassHom K a = 1 from MonoidHom.mem_ker.1 ha, map_one]

/-- The continuous multiplicative Galois character supplied by global CFT. -/
noncomputable def galoisHomOfClassCharacter {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) :
    Gal(New.Ω/K) →* Multiplicative New.QZ :=
  (New.exists_comp_artinMap Gal(New.Ω/K) (classTheta κ) (classTheta_continuous κ)
    (fun (x : Kˣ) _ ↦ classTheta_principal κ x)).choose

lemma galoisHomOfClassCharacter_continuous {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) :
    Continuous (galoisHomOfClassCharacter κ) :=
  (New.exists_comp_artinMap Gal(New.Ω/K) (classTheta κ) (classTheta_continuous κ)
    (fun (x : Kˣ) _ ↦ classTheta_principal κ x)).choose_spec.1

lemma galoisHomOfClassCharacter_apply {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ)
    (a : (New.𝔸f K)ˣ) (g : Gal(New.Ω/K))
    (hg : New.artinMap Gal(New.Ω/K) a = (g : TopologicalAbelianization Gal(New.Ω/K))) :
    galoisHomOfClassCharacter κ g = classTheta κ a :=
  (New.exists_comp_artinMap Gal(New.Ω/K) (classTheta κ) (classTheta_continuous κ)
    (fun (x : Kˣ) _ ↦ classTheta_principal κ x)).choose_spec.2 a g hg

/-- The same Galois character in additive `ℚ/ℤ` form. -/
noncomputable def galoisQZOfClassCharacter {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) : New.QZChar Gal(New.Ω/K) :=
  ⟨fun g ↦ (galoisHomOfClassCharacter κ g).toAdd,
    continuous_toAdd.comp (galoisHomOfClassCharacter_continuous κ), by simp⟩

lemma galoisQZOfClassCharacter_apply {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ)
    (a : (New.𝔸f K)ˣ) (g : Gal(New.Ω/K))
    (hg : New.artinMap Gal(New.Ω/K) a = (g : TopologicalAbelianization Gal(New.Ω/K))) :
    (galoisQZOfClassCharacter κ : Gal(New.Ω/K) → New.QZ) g = (κ (ideleClassHom K a)).toAdd := by
  exact congrArg Multiplicative.toAdd (galoisHomOfClassCharacter_apply κ a g hg)

lemma galoisQZOfClassCharacter_principal {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) (x : Kˣ) :
    New.QZChar.abelianLift (galoisQZOfClassCharacter κ)
      (New.artinMap Gal(New.Ω/K) (New.principalIdele x)) = 1 := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
    (New.artinMap Gal(New.Ω/K) (New.principalIdele x))
  rw [← hg, New.QZChar.abelianLift_mk]
  change Multiplicative.ofAdd ((galoisQZOfClassCharacter κ : Gal(New.Ω/K) → New.QZ) g) = 1
  rw [galoisQZOfClassCharacter_apply κ _ g hg.symm]
  exact classTheta_principal κ x

lemma galoisQZOfClassCharacter_sq {K : Type} [Field K] [EmbeddedNumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ} (hκ : κ ^ 2 = 1) :
    (2 : ℕ) • galoisQZOfClassCharacter κ = 0 := by
  ext g
  change (2 : ℕ) • (galoisHomOfClassCharacter κ g).toAdd = 0
  rw [← _root_.toAdd_pow]
  obtain ⟨a, ha⟩ := New.artinMap_surjective Gal(New.Ω/K)
    (g : TopologicalAbelianization Gal(New.Ω/K))
  rw [galoisHomOfClassCharacter_apply κ a g ha]
  have hsquare : (classTheta κ a) ^ (2 : ℕ) = 1 := by
    calc
      (κ (ideleClassHom K a)) ^ (2 : ℕ) = (κ ^ (2 : ℕ)) (ideleClassHom K a) := rfl
      _ = (1 : ClassGroup (𝓞 K) →* Multiplicative New.QZ) (ideleClassHom K a) := by rw [hκ]
      _ = 1 := rfl
  rw [hsquare]
  rfl

lemma galoisQZOfClassCharacter_ne_zero {K : Type} [Field K] [EmbeddedNumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ} (hκ : κ ≠ 1) :
    galoisQZOfClassCharacter κ ≠ 0 := by
  intro hzero
  apply hκ
  ext C
  obtain ⟨a, rfl⟩ := ideleClassHom_surjective K C
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.artinMap Gal(New.Ω/K) a)
  have hval := galoisQZOfClassCharacter_apply κ a g hg.symm
  rw [hzero] at hval
  simpa using hval.symm

lemma galoisQZOfClassCharacter_inertia {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) (v : New.FinPlace K) :
    New.inertiaGroup Gal(New.Ω/K) (New.placeOver v) ≤
      New.QZChar.ker (galoisQZOfClassCharacter κ) := by
  apply (v.isPlaceOver_placeOver.artinAt_units_trivial_iff_inertiaGroup_le
    (galoisQZOfClassCharacter κ)).1
  intro u hu
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.artinMap Gal(New.Ω/K) (New.locIdele v u))
  rw [← New.artinMap_locIdele, ← hg, New.QZChar.abelianLift_mk]
  change Multiplicative.ofAdd ((galoisQZOfClassCharacter κ : Gal(New.Ω/K) → New.QZ) g) = 1
  rw [galoisQZOfClassCharacter_apply κ _ g hg.symm]
  have hmem : New.locIdele v u ∈ (ideleClassHom K).ker := by
    rw [ideleClassHom_ker]
    exact Subgroup.mem_sup_right (New.locIdele_mem_idelesUnitOff hu)
  change κ (ideleClassHom K (New.locIdele v u)) = 1
  rw [show ideleClassHom K (New.locIdele v u) = 1 from MonoidHom.mem_ker.1 hmem, map_one]

#check @galoisQZOfClassCharacter_sq
#check @galoisQZOfClassCharacter_ne_zero
#check @galoisQZOfClassCharacter_inertia

end K28Backward
