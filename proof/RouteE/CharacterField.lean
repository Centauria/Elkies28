import RouteE.DirichletBridge
import RouteE.EntireQuotient
import K28BDFPrimePower
import K28QuadraticFrobenius
import QuadraticLandauBridge
import K28Audit.AxiomCheck

/-!
# Class-character fields of arbitrary finite degree

The older files use the name `classQuadraticH` for historical reasons, but its
definition is the fixed field of the kernel of an arbitrary ideal-class
character.  This file removes the quadratic hypothesis from the degree,
discriminant, abelian-factorization, and ray-class dictionary statements.
-/

open scoped NumberField Classical Pointwise BigOperators
open New NumberField IsDedekindDomain QuotientGroup

noncomputable section

namespace Elkies28.RouteE

open K28Backward

/-- The degree of the abelian class field cut out by `κ`. -/
def classCharacterDegree {K : Type} [Field K] [NumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) : ℕ :=
  Nat.card κ.range

/-- A nontrivial class character has at least two values. -/
theorem classCharacterDegree_ge_two {K : Type} [Field K] [NumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ} (hκ : κ ≠ 1) :
    2 ≤ classCharacterDegree κ := by
  obtain ⟨y, hy⟩ : ∃ y, κ y ≠ 1 := by
    by_contra! hall
    apply hκ
    ext y
    exact hall y
  let r : κ.range := ⟨κ y, ⟨y, rfl⟩⟩
  have hr : (r : Multiplicative New.QZ) ≠ 1 := hy
  haveI : Nontrivial κ.range := by
    refine ⟨⟨r, 1, ?_⟩⟩
    intro heq
    exact hr (congrArg Subtype.val heq)
  exact Finite.one_lt_card

/-- The fixed field has relative degree equal to the size of the character
range.  In particular, no quadraticity hypothesis is needed. -/
theorem finrank_classQuadraticH_eq {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) :
    Module.finrank K (classQuadraticH κ) = classCharacterDegree κ := by
  let ξ := galoisQZOfClassCharacter κ
  have hker : ((New.QZChar.abelianLift ξ).comp (New.artinMap Gal(New.Ω/K))).ker =
      (classTheta κ).ker := by
    ext a
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.artinMap Gal(New.Ω/K) a)
    have hval := galoisQZOfClassCharacter_apply κ a g hg.symm
    change New.QZChar.abelianLift ξ (New.artinMap Gal(New.Ω/K) a) = 1 ↔
      classTheta κ a = 1
    rw [← hg, New.QZChar.abelianLift_mk]
    rw [hval]
    rfl
  have hmain := New.index_ker_abelianLift_comp_artinMap
    (Γ := Gal(New.Ω/K)) (χ := ξ) (L := classQuadraticH κ)
  calc
    Module.finrank K (classQuadraticH κ) =
        ((New.QZChar.abelianLift ξ).comp (New.artinMap Gal(New.Ω/K))).ker.index :=
      hmain.symm
    _ = (classTheta κ).ker.index := congrArg Subgroup.index hker
    _ = κ.ker.index := by
      change (κ.ker.comap (ideleClassHom K)).index = κ.ker.index
      exact Subgroup.index_comap_of_surjective _ (ideleClassHom_surjective K)
    _ = classCharacterDegree κ := Subgroup.index_ker κ

section ActualK28

local instance characterFieldAlgebraKΩ : Algebra K28Cubic.K New.Ω :=
  (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- The absolute degree of the selected class field is `3 * d`. -/
theorem finrank_rat_classQuadraticH
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) :
    Module.finrank ℚ (classQuadraticH κ) = 3 * classCharacterDegree κ := by
  have h := Module.finrank_mul_finrank ℚ K28Cubic.K (classQuadraticH κ)
  rw [K28Cubic.finrank_K, finrank_classQuadraticH_eq] at h
  simpa [Nat.mul_comm] using h.symm

end ActualK28

/-- Different-discriminant tower formula for an arbitrary everywhere-unramified
class-character extension. -/
theorem natAbs_discr_classQuadraticH_pow
    {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) :
    (NumberField.discr (classQuadraticH κ)).natAbs =
      (NumberField.discr K).natAbs ^ classCharacterDegree κ := by
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    K (𝓞 K) (classQuadraticH κ) (𝓞 (classQuadraticH κ)),
    differentIdeal_classQuadraticH, finrank_classQuadraticH_eq]
  simp

/-- The selected class field is totally real whenever the base is.  The
existing infinity argument is already valid for arbitrary class characters. -/
theorem isTotallyReal_classQuadraticH
    {K : Type} [Field K] [EmbeddedNumberField K] [NumberField.IsTotallyReal K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) :
    NumberField.IsTotallyReal (classQuadraticH κ) :=
  K28Backward.isTotallyReal_classQuadraticH κ

section ActualK28

local instance characterFieldAlgebraKΩ' : Algebra K28Cubic.K New.Ω :=
  (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- The logarithmic absolute discriminant scales by the relative degree. -/
theorem fieldLogDiscriminant_classQuadraticH
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) :
    fieldLogDiscriminant (classQuadraticH κ) =
      (classCharacterDegree κ : ℝ) * k28LogDiscriminant := by
  have hD : |(NumberField.discr (classQuadraticH κ) : ℝ)| =
      |(NumberField.discr K28Cubic.K : ℝ)| ^ classCharacterDegree κ := by
    simpa only [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, Nat.cast_pow] using
      congrArg (fun n : ℕ => (n : ℝ)) (natAbs_discr_classQuadraticH_pow κ)
  rw [fieldLogDiscriminant, hD, Real.log_pow, ← k28_fieldLogDiscriminant,
    fieldLogDiscriminant]

/-- The quotient by the character kernel is commutative and finite. -/
local instance classCharacterQuotientCommGroup
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) :
    CommGroup (Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup) :=
  { (inferInstance : Group (Gal(New.Ω/K28Cubic.K) ⧸
      (classQuadraticU κ).toSubgroup)) with
    mul_comm := IsMulCommutative.is_comm.comm }

local instance classCharacterQuotientFinite
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) :
    Finite (Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup) :=
  (classQuadraticU κ).toSubgroup.quotient_finite_of_isOpen (classQuadraticU κ).isOpen'

local instance classCharacterQuotientFintype
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) :
    Fintype (Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup) :=
  Fintype.ofFinite _

local instance classCharacterHomFintype
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) :
    Fintype ((Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup) →*
      Multiplicative New.QZ) := Fintype.ofFinite _

/-- The nonprincipal characters of the finite abelian Galois quotient. -/
def classCharNontrivial
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) :
    Finset ((Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup) →*
      Multiplicative New.QZ) :=
  Finset.univ.filter (fun ψ => ψ ≠ 1)

/-- The product of all nonprincipal Artin--Hecke factors. -/
def classCharacterL
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) : ℂ → ℂ :=
  fun s => ∏ ψ ∈ classCharNontrivial κ,
    New.QZChar.artinHeckeL (New.pullbackQZChar (classQuadraticU κ) ψ) s

private lemma differentiable_finset_prod {ι : Type*} (t : Finset ι)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ t, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun z => ∏ i ∈ t, f i z) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hmul : (fun z => ∏ i ∈ insert a t, f i z) =
        fun z => f a z * ∏ i ∈ t, f i z :=
      funext fun z => Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Every class-character product is entire. -/
theorem differentiable_classCharacterL
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) :
    Differentiable ℂ (classCharacterL κ) := by
  unfold classCharacterL
  apply differentiable_finset_prod
  intro ψ hψ
  exact New.QZChar.differentiable_artinHeckeL _

/-- The pole-removed Dedekind zeta factorization for arbitrary finite abelian
class-character fields.  It is in fact valid at every complex point. -/
theorem classCharacter_P_factorization
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ)
    (s : ℂ) (_hs : 1 < s.re) :
    ElkiesAnalyticInterface.P (classQuadraticH κ) s =
      ElkiesAnalyticInterface.P K28Cubic.K s * classCharacterL κ s := by
  simpa only [classCharacterL, classCharNontrivial] using
    (ElkiesQuadraticLandauBridge.P_eq_P_mul_prod_artinHeckeL
      (classQuadraticU κ) s)

/-- There are exactly `d - 1` nonprincipal characters of the degree-`d`
finite abelian quotient. -/
theorem card_classCharNontrivial
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) :
    (classCharNontrivial κ).card = classCharacterDegree κ - 1 := by
  let G := Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup
  have hcard_G : Nat.card G = Module.finrank K28Cubic.K (classQuadraticH κ) := by
    change (classQuadraticU κ).toSubgroup.index =
      Module.finrank K28Cubic.K (classQuadraticH κ)
    exact (New.eq_fixingSubgroup_of_isProGalois
      (Γ := Gal(New.Ω/K28Cubic.K)) (K := K28Cubic.K)
      (L := classQuadraticH κ) (V := (classQuadraticU κ).toSubgroup)).2
  have hcard : Fintype.card G = classCharacterDegree κ := by
    rw [← Nat.card_eq_fintype_card, hcard_G, finrank_classQuadraticH_eq]
  calc
    (classCharNontrivial κ).card = Fintype.card (G →* Multiplicative New.QZ) - 1 := by
      simp [classCharNontrivial, Finset.filter_ne', G]
    _ = Fintype.card G - 1 := by rw [New.card_hom_mulQZ G]
    _ = classCharacterDegree κ - 1 := by rw [hcard]

end ActualK28

/-- A pulled-back quotient character kills every subgroup contained in the
quotient kernel. -/
private lemma inertia_le_ker_pullbackQZChar
    {K : Type} [Field K] [EmbeddedNumberField K]
    (U : OpenSubgroup Gal(New.Ω/K)) [U.toSubgroup.Normal]
    (ψ : (Gal(New.Ω/K) ⧸ U.toSubgroup) →* Multiplicative New.QZ)
    (v : New.FinPlace K)
    (hU : New.inertiaGroup Gal(New.Ω/K) (New.placeOver v) ≤ U.toSubgroup) :
    New.inertiaGroup Gal(New.Ω/K) (New.placeOver v) ≤
      New.QZChar.ker (New.pullbackQZChar U ψ) := by
  intro g hg
  rw [New.QZChar.mem_ker_iff, ← ofAdd_eq_one, ← New.QZChar.toHom_apply,
    New.pullbackQZChar_apply, (QuotientGroup.eq_one_iff g).2 (hU hg), map_one]

private lemma classQuadraticU_pullback_inertia
    {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ)
    (ψ : (Gal(New.Ω/K) ⧸ (classQuadraticU κ).toSubgroup) →* Multiplicative New.QZ)
    (v : New.FinPlace K) :
    New.inertiaGroup Gal(New.Ω/K) (New.placeOver v) ≤
      New.QZChar.ker (New.pullbackQZChar (classQuadraticU κ) ψ) := by
  apply inertia_le_ker_pullbackQZChar
  exact galoisQZOfClassCharacter_inertia κ v

private lemma rayClass_modulus_eq_top_of_inertia
    {K : Type} [Field K] [EmbeddedNumberField K]
    (ξ : New.QZChar Gal(New.Ω/K))
    (hξ : ∀ v : New.FinPlace K,
      New.inertiaGroup Gal(New.Ω/K) (New.placeOver v) ≤ New.QZChar.ker ξ) :
    (New.QZChar.exists_rayClassChar ξ).choose = ⊤ := by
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
  have htop := (hspec.2.choose_spec.1 v).2 (hξ v)
  have hsup : v.asIdeal ⊔ m = v.asIdeal := sup_eq_left.2 hmP
  rw [hsup] at htop
  exact v.isPrime.ne_top htop

/-- The CFT-selected modulus of a pulled-back quotient character. -/
def classCharRayMod {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ)
    (ψ : (Gal(New.Ω/K) ⧸ (classQuadraticU κ).toSubgroup) →* Multiplicative New.QZ) :
    Ideal (𝓞 K) :=
  (New.QZChar.exists_rayClassChar (New.pullbackQZChar (classQuadraticU κ) ψ)).choose

theorem classCharRayMod_ne_bot {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ)
    (ψ : (Gal(New.Ω/K) ⧸ (classQuadraticU κ).toSubgroup) →* Multiplicative New.QZ) :
    classCharRayMod κ ψ ≠ ⊥ :=
  (New.QZChar.exists_rayClassChar
    (New.pullbackQZChar (classQuadraticU κ) ψ)).choose_spec.1

/-- Every pulled-back character is unramified at all finite places, so its
CFT-selected modulus is `⊤`. -/
theorem classCharRayMod_eq_top {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ)
    (ψ : (Gal(New.Ω/K) ⧸ (classQuadraticU κ).toSubgroup) →* Multiplicative New.QZ) :
    classCharRayMod κ ψ = ⊤ := by
  unfold classCharRayMod
  exact rayClass_modulus_eq_top_of_inertia _ (classQuadraticU_pullback_inertia κ ψ)

/-- The CFT-selected narrow ray-class character of a pulled-back quotient
character. -/
def classCharRay {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ)
    (ψ : (Gal(New.Ω/K) ⧸ (classQuadraticU κ).toSubgroup) →* Multiplicative New.QZ) :
    DedekindZetaZeroFree.RayClassCharacter K (classCharRayMod κ ψ) :=
  (New.QZChar.exists_rayClassChar
    (New.pullbackQZChar (classQuadraticU κ) ψ)).choose_spec.2.choose

theorem classCharRay_nonprincipal {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ)
    {ψ : (Gal(New.Ω/K) ⧸ (classQuadraticU κ).toSubgroup) →* Multiplicative New.QZ}
    (hψ : ψ ≠ 1) : ¬ (classCharRay κ ψ).IsPrincipal := by
  intro hp
  apply hψ
  apply (New.pullbackQZChar_eq_zero_iff (classQuadraticU κ) ψ).1
  exact (New.QZChar.exists_rayClassChar
    (New.pullbackQZChar (classQuadraticU κ) ψ)).choose_spec.2.choose_spec.2.2.1 hp

theorem norm_classCharRay_le_one {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ)
    (ψ : (Gal(New.Ω/K) ⧸ (classQuadraticU κ).toSubgroup) →* Multiplicative New.QZ)
    (I : Ideal (𝓞 K)) : ‖classCharRay κ ψ I‖ ≤ 1 :=
  New.norm_rayClassChar_le_one K (classCharRayMod_ne_bot κ ψ) (classCharRay κ ψ) I

/-- The Artin--Hecke factor is definitionally the entire ray Hecke function of
the selected character. -/
theorem artinHeckeL_pullback_eq_entireRayHeckeL
    {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ)
    (ψ : (Gal(New.Ω/K) ⧸ (classQuadraticU κ).toSubgroup) →* Multiplicative New.QZ) :
    New.QZChar.artinHeckeL (New.pullbackQZChar (classQuadraticU κ) ψ) =
      New.entireRayHeckeL K (classCharRay κ ψ) := rfl

/-- At a prime killed by the original class character, Frobenius lies in the
quotient kernel.  Consequently every quotient character has value one there;
no quadraticity or inversion argument is required. -/
theorem classCharRay_apply_of_kappa_eq_one
    {K : Type} [Field K] [EmbeddedNumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ}
    {ψ : (Gal(New.Ω/K) ⧸ (classQuadraticU κ).toSubgroup) →* Multiplicative New.QZ}
    {v : New.FinPlace K} (hκv : κ v.classGroupMk = 1) :
    classCharRay κ ψ v.asIdeal = 1 := by
  obtain ⟨φ, hφ, hlocal⟩ := v.isPlaceOver_placeOver.exists_isFrob_localArtin_eq_inv
    (Γ := Gal(New.Ω/K)) (v_uniformizer v)
  have hunr := classQuadraticU_pullback_inertia κ ψ v
  have hsym : New.artinMap Gal(New.Ω/K) (New.locIdele v (New.uniformizer v)) =
      ((φ⁻¹ : Gal(New.Ω/K)) : TopologicalAbelianization Gal(New.Ω/K)) := by
    rw [New.artinMap_locIdele]
    exact v.isPlaceOver_placeOver.artinAt_eq_of_localArtin_eq hlocal
  have heval := galoisHomOfClassCharacter_apply κ
    (New.locIdele v (New.uniformizer v)) φ⁻¹ hsym
  change _ = κ (ideleClassHom K (New.locIdele v (New.uniformizer v))) at heval
  rw [ideleClassHom_uniformizer, hκv] at heval
  have hginv : (galoisHomOfClassCharacter κ φ)⁻¹ = 1 := by
    simpa using heval
  have hg : galoisHomOfClassCharacter κ φ = 1 := inv_eq_one.mp hginv
  have hφU : (φ : Gal(New.Ω/K)) ∈ (classQuadraticU κ).toSubgroup := by
    change (φ : Gal(New.Ω/K)) ∈ New.QZChar.ker (galoisQZOfClassCharacter κ)
    rw [New.QZChar.mem_ker_iff]
    change (galoisHomOfClassCharacter κ (φ : Gal(New.Ω/K))).toAdd = 0
    rw [hg]
    rfl
  have hto : New.QZChar.toHom
      (New.pullbackQZChar (classQuadraticU κ) ψ) φ = 1 := by
    rw [New.pullbackQZChar_apply,
      (QuotientGroup.eq_one_iff (φ : Gal(New.Ω/K))).2 hφU, map_one]
  have hval := New.QZChar.artinHeckeChar_prime_of_unramified
    (New.pullbackQZChar (classQuadraticU κ) ψ) hunr hφ
  change classCharRay κ ψ v.asIdeal = _ at hval
  rw [hval, hto]
  simp

/-- Below any cutoff where all prime classes are killed by `κ`, every pulled-
back ray character has the untwisted grouped prime-power coefficients. -/
theorem classCharRay_vonMangoldt_eq_of_small
    {K : Type} [Field K] [EmbeddedNumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ} {T : ℕ}
    (hsmall : ∀ v : New.FinPlace K, v.asIdeal.absNorm < T → κ v.classGroupMk = 1)
    {n : ℕ} (hn : n < T)
    (ψ : (Gal(New.Ω/K) ⧸ (classQuadraticU κ).toSubgroup) →* Multiplicative New.QZ) :
    New.vonMangoldtRay K (classCharRay κ ψ) n = (New.vonMangoldtK K n : ℂ) := by
  apply Elkies28.BDFExact.vonMangoldtRay_eq_vonMangoldtK_of_small
    K (classCharRay κ ψ) T n _ hn
  intro v hv
  exact classCharRay_apply_of_kappa_eq_one (hsmall v hv)

#print sig classCharacterDegree
#print sig classCharacterDegree_ge_two
#print sig finrank_classQuadraticH_eq
#print sig finrank_rat_classQuadraticH
#print sig natAbs_discr_classQuadraticH_pow
#print sig isTotallyReal_classQuadraticH
#print sig fieldLogDiscriminant_classQuadraticH
#print sig classCharNontrivial
#print sig classCharacterL
#print sig differentiable_classCharacterL
#print sig classCharacter_P_factorization
#print sig card_classCharNontrivial
#print sig classCharRayMod
#print sig classCharRayMod_ne_bot
#print sig classCharRayMod_eq_top
#print sig classCharRay
#print sig classCharRay_nonprincipal
#print sig norm_classCharRay_le_one
#print sig artinHeckeL_pullback_eq_entireRayHeckeL
#print sig classCharRay_apply_of_kappa_eq_one
#print sig classCharRay_vonMangoldt_eq_of_small

assert_axioms_only classCharacterDegree
assert_axioms_only classCharacterDegree_ge_two
assert_axioms_only finrank_classQuadraticH_eq
assert_axioms_only finrank_rat_classQuadraticH
assert_axioms_only natAbs_discr_classQuadraticH_pow
assert_axioms_only isTotallyReal_classQuadraticH
assert_axioms_only fieldLogDiscriminant_classQuadraticH
assert_axioms_only classCharNontrivial
assert_axioms_only classCharacterL
assert_axioms_only differentiable_classCharacterL
assert_axioms_only classCharacter_P_factorization
assert_axioms_only card_classCharNontrivial
assert_axioms_only classCharRayMod
assert_axioms_only classCharRayMod_ne_bot
assert_axioms_only classCharRayMod_eq_top
assert_axioms_only classCharRay
assert_axioms_only classCharRay_nonprincipal
assert_axioms_only norm_classCharRay_le_one
assert_axioms_only artinHeckeL_pullback_eq_entireRayHeckeL
assert_axioms_only classCharRay_apply_of_kappa_eq_one
assert_axioms_only classCharRay_vonMangoldt_eq_of_small

end Elkies28.RouteE
