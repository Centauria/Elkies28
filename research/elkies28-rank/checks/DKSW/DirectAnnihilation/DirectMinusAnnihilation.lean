import New.Congruences.FirstOrder.RibetLayerMinus
import New.Congruences.FirstOrder.RitterWeissLayerCharacters
import IntegralMinusInjection

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField New.BrumerStark
open scoped MonoidAlgebra TensorProduct DiscreteCoefficients Classical

/-- An integral group-ring word with equal coefficients on the two fibres of an
involution-tracking Boolean character factors through `1 + c`.  The sum over one
chosen fibre is an explicit factor; no division by two is used. -/
theorem sum_single_eq_one_add_mul_of_involution
    {G : Type*} [CommGroup G] [Fintype G] (c : G) (hc : c * c = 1)
    (ε : G → Bool) (hε : ∀ s, ε (c * s) = !ε s)
    (a : G → ℤ) (ha : ∀ s, a (c * s) = a s) :
    ∃ A : ℤ[G],
      (∑ s : G, MonoidAlgebra.single s (a s)) =
        (1 + MonoidAlgebra.of ℤ G c) * A := by
  let P : Finset G := Finset.univ.filter (fun s ↦ ε s)
  let N : Finset G := Finset.univ.filter (fun s ↦ !ε s)
  let A : ℤ[G] := ∑ s ∈ P, MonoidAlgebra.single s (a s)
  have hcc (s : G) : c * (c * s) = s := by
    rw [← mul_assoc, hc, one_mul]
  have hPN : (∑ s ∈ N, MonoidAlgebra.single s (a s)) =
      ∑ s ∈ P, MonoidAlgebra.single (c * s) (a s) := by
    symm
    apply Finset.sum_bij (fun s _ ↦ c * s)
    · intro s hs
      have hεs : ε s = true := (Finset.mem_filter.mp hs).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hε, hεs]
      rfl
    · intro s _ t _ h
      exact mul_left_cancel h
    · intro t ht
      have hεt : ε t = false := by
        have := (Finset.mem_filter.mp ht).2
        simpa using this
      refine ⟨c * t, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hε, hεt]
        rfl
      · exact hcc t
    · intro s hs
      rw [ha]
  refine ⟨A, ?_⟩
  rw [add_mul, one_mul]
  rw [show MonoidAlgebra.of ℤ G c * A =
      ∑ s ∈ P, MonoidAlgebra.single (c * s) (a s) by
    simp only [A, Finset.mul_sum, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single, one_mul]]
  rw [← hPN]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun s ↦ ε s)
    (fun s ↦ MonoidAlgebra.single s (a s))).symm

/-- The same explicit factorization in the `ℤ`-scalar/`MonoidAlgebra.of`
notation used by the dyadic Stickelberger word. -/
theorem sum_smul_of_eq_one_add_mul_of_involution
    {G : Type*} [CommGroup G] [Fintype G] (c : G) (hc : c * c = 1)
    (ε : G → Bool) (hε : ∀ s, ε (c * s) = !ε s)
    (a : G → ℤ) (ha : ∀ s, a (c * s) = a s) :
    ∃ A : ℤ[G],
      (∑ s : G, a s • MonoidAlgebra.of ℤ G s) =
        (1 + MonoidAlgebra.of ℤ G c) * A := by
  simpa only [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one] using
    sum_single_eq_one_add_mul_of_involution c hc ε hε a ha

/-- A factor through `1 + c` gives integral membership in `normImage`, before
any tensoring or character localization. -/
theorem smul_mem_normImage_of_eq_one_add_mul
    {D N : Type} [Group D] [AddCommGroup N] [Module ℤ[D] N]
    (c : D) {θ A : ℤ[D]} (hθ : θ = (1 + MonoidAlgebra.of ℤ D c) * A) (t : N) :
    θ • t ∈ normImage c N := by
  rw [hθ, mul_smul]
  refine ⟨A • t, ?_⟩
  change A • t + MonoidAlgebra.of ℤ D c • (A • t) =
    (1 + MonoidAlgebra.of ℤ D c) • (A • t)
  rw [add_smul, one_smul]

/-- The quotient class and its pure dyadic tensor vanish integrally. -/
theorem one_tmul_quotient_eq_zero_of_mem_normImage
    {D N : Type} [Group D] [AddCommGroup N] [Module ℤ[D] N]
    (c : D) {q : N} (hq : q ∈ normImage c N) :
    (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk q : N ⧸ normImage c N) = 0 := by
  rw [(Submodule.Quotient.mk_eq_zero (normImage c N)).mpr hq, TensorProduct.tmul_zero]

section ActualLayer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
local notation "realBase" => maximalRealSubfield E
local instance (b : ℕ) : Algebra realBase (layerField 2 E b) := layerBaseAlgebra b
variable (b : ℕ)
local notation "H" => layerField 2 E b
local notation "G" => H ≃ₐ[realBase] H
local notation "c" => layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

attribute [local instance] New.OddPart.SelmerLayer.ribetLayerCommGroup

/-- Signed coefficient equality makes the literal inverse-class word a
multiple of `1 + c` in the integral group ring of the actual layer. -/
theorem inverseClassTheta_eq_one_add_conj_mul_of_signed
    (θ : labels → ℤ)
    (hpair : ∀ u : (ZMod (2 ^ b))ˣ, θ (u, 1) = θ (-u, -1)) :
    ∃ A : ℤ[G], inverseClassTheta (E := E) b θ =
      (1 + MonoidAlgebra.of ℤ G c) * A := by
  have hc : c * c = (1 : G) := layerConj_sq b
  have hlabel : (layerLabelEquiv (ℓ := 2) b c).val = (-1, -1) := by
    rw [layerLabelEquiv_apply]
    simp [layerClass]
  let ε : G → Bool := fun s ↦ decide ((layerLabelEquiv (ℓ := 2) b s).val.2 = 1)
  let a : G → ℤ := fun s ↦ θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹
  have hε : ∀ s, ε (c * s) = !ε s := by
    intro s
    simp only [ε, map_mul]
    change decide (((layerLabelEquiv (ℓ := 2) b c).val *
      (layerLabelEquiv (ℓ := 2) b s).val).2 = 1) =
        !decide ((layerLabelEquiv (ℓ := 2) b s).val.2 = 1)
    rw [hlabel]
    change decide ((-1 : ℤˣ) * (layerLabelEquiv (ℓ := 2) b s).val.2 = 1) = _
    rcases Int.units_eq_one_or (layerLabelEquiv (ℓ := 2) b s).val.2 with he | he <;>
      rw [he] <;> decide
  have hconj (r : labels) : θ ((-1, -1) * r) = θ r := by
    rcases r with ⟨u, e⟩
    rcases Int.units_eq_one_or e with rfl | rfl
    · simpa using (hpair u).symm
    · simpa using hpair (-u)
  have ha : ∀ s, a (c * s) = a s := by
    intro s
    simp only [a, map_mul]
    change θ (((layerLabelEquiv (ℓ := 2) b c).val *
      (layerLabelEquiv (ℓ := 2) b s).val)⁻¹) = _
    rw [hlabel]
    simpa [mul_inv_rev, mul_comm] using
      hconj ((layerLabelEquiv (ℓ := 2) b s).val⁻¹)
  obtain ⟨A, hA⟩ := sum_smul_of_eq_one_add_mul_of_involution c hc ε hε a ha
  refine ⟨A, ?_⟩
  rw [inverseClassTheta_eq_sum_galois]
  exact hA

/-- On any actual integral `G`-module, signed coefficient equality puts the
Stickelberger action in the image of `1 + c`. -/
theorem inverseClassTheta_smul_mem_normImage_of_signed
    (θ : labels → ℤ)
    (hpair : ∀ u : (ZMod (2 ^ b))ˣ, θ (u, 1) = θ (-u, -1))
    (N : Type) [AddCommGroup N] [Module ℤ[G] N] (t : N) :
    inverseClassTheta (E := E) b θ • t ∈ normImage c N := by
  obtain ⟨A, hA⟩ := inverseClassTheta_eq_one_add_conj_mul_of_signed (E := E) b θ hpair
  exact smul_mem_normImage_of_eq_one_add_mul c hA t

/-- Integral vanishing in the minus quotient, with no tensoring. -/
theorem inverseClassTheta_quotient_eq_zero_of_signed
    (θ : labels → ℤ)
    (hpair : ∀ u : (ZMod (2 ^ b))ˣ, θ (u, 1) = θ (-u, -1))
    (N : Type) [AddCommGroup N] [Module ℤ[G] N] (t : N) :
    (Submodule.Quotient.mk (inverseClassTheta (E := E) b θ • t) :
      N ⧸ normImage c N) = 0 := by
  exact (Submodule.Quotient.mk_eq_zero (normImage c N)).mpr
    (inverseClassTheta_smul_mem_normImage_of_signed (E := E) b θ hpair N t)

/-- The literal dyadic minus-cone annihilation input, proved directly from the
signed coefficient symmetry rather than from a Fitting-ideal membership. -/
theorem inverseClassTheta_one_tmul_quotient_eq_zero_of_signed
    (θ : labels → ℤ)
    (hpair : ∀ u : (ZMod (2 ^ b))ˣ, θ (u, 1) = θ (-u, -1))
    (N : Type) [AddCommGroup N] [Module ℤ[G] N] (t : N) :
    (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk
      (inverseClassTheta (E := E) b θ • t) : N ⧸ normImage c N) = 0 := by
  exact one_tmul_quotient_eq_zero_of_mem_normImage c
    (inverseClassTheta_smul_mem_normImage_of_signed (E := E) b θ hpair N t)

#print axioms inverseClassTheta_eq_one_add_conj_mul_of_signed
#print axioms inverseClassTheta_smul_mem_normImage_of_signed
#print axioms inverseClassTheta_quotient_eq_zero_of_signed
#print axioms inverseClassTheta_one_tmul_quotient_eq_zero_of_signed


section FullRayTransport
local notation "w" => layerRealPlace (ℓ := 2) (E := E) b

/-- Signed coefficient equality gives genuine integral annihilation on the
full `S = ∅` ray-minus group, through the one-real-place Ritter--Weiss injection. -/
theorem full_rayClass_inverseClassTheta_quotient_eq_zero_of_signed
    (q : FinPlace realBase)
    (z : New.Z2 (galoisClassRep realBase H))
    (p : New.Z2 (localRep (F := realBase) (Sum.inr w)))
    (h : CompatibleClasses p z (subgroupIncl (archDecomposition realBase w))
      (placeIntertwiner (.inr w)))
    (θ : labels → ℤ)
    (hpair : ∀ u : (ZMod (2 ^ b))ˣ, θ (u, 1) = θ (-u, -1))
    (x : (galoisClassRep realBase H).asModule) :
    let Θ := inverseClassTheta (E := E) b θ
    let V := rayUnits (K := H) q
    (Submodule.Quotient.mk
      ((New.OddPart.RitterWeiss.finiteRayProjection H V).toAdditive
        ((galoisClassRep realBase H).asModuleEquiv (Θ • x))) :
      Additive ((𝔸f H)ˣ ⧸ (principalIdele.range ⊔ V)) ⧸
        rayNorm (galoisClassRep realBase H) V c) = 0 := by
  intro Θ V
  letI : IsGalois realBase H := isGalois_layer_over_real (ℓ := 2) (E := E) b
  exact realPlaceRay_quotient_eq_zero_of_smul w q c (layerConj_sq b)
    (layerConj_fixes_place b) z p h Θ
    (fun t ↦ inverseClassTheta_quotient_eq_zero_of_signed (E := E) b θ hpair
      (realPlaceAssembledModule w q z p h) t) x

/-- The same full-ray conclusion after dyadic base change. -/
theorem full_rayClass_inverseClassTheta_tmul_eq_zero_of_signed
    (q : FinPlace realBase)
    (z : New.Z2 (galoisClassRep realBase H))
    (p : New.Z2 (localRep (F := realBase) (Sum.inr w)))
    (h : CompatibleClasses p z (subgroupIncl (archDecomposition realBase w))
      (placeIntertwiner (.inr w)))
    (θ : labels → ℤ)
    (hpair : ∀ u : (ZMod (2 ^ b))ˣ, θ (u, 1) = θ (-u, -1))
    (x : (galoisClassRep realBase H).asModule) :
    let Θ := inverseClassTheta (E := E) b θ
    let V := rayUnits (K := H) q
    (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk
      ((New.OddPart.RitterWeiss.finiteRayProjection H V).toAdditive
        ((galoisClassRep realBase H).asModuleEquiv (Θ • x))) :
      Additive ((𝔸f H)ˣ ⧸ (principalIdele.range ⊔ V)) ⧸
        rayNorm (galoisClassRep realBase H) V c) = 0 := by
  intro Θ V
  rw [full_rayClass_inverseClassTheta_quotient_eq_zero_of_signed (E := E) b q z p h θ hpair x,
    TensorProduct.tmul_zero]

/-- The same representative also vanishes after localization away from two. -/
theorem full_rayClass_inverseClassTheta_awayTwo_tmul_eq_zero_of_signed
    (q : FinPlace realBase)
    (z : New.Z2 (galoisClassRep realBase H))
    (p : New.Z2 (localRep (F := realBase) (Sum.inr w)))
    (h : CompatibleClasses p z (subgroupIncl (archDecomposition realBase w))
      (placeIntertwiner (.inr w)))
    (θ : labels → ℤ)
    (hpair : ∀ u : (ZMod (2 ^ b))ˣ, θ (u, 1) = θ (-u, -1))
    (x : (galoisClassRep realBase H).asModule) :
    let Θ := inverseClassTheta (E := E) b θ
    let V := rayUnits (K := H) q
    (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ] (Submodule.Quotient.mk
      ((New.OddPart.RitterWeiss.finiteRayProjection H V).toAdditive
        ((galoisClassRep realBase H).asModuleEquiv (Θ • x))) :
      Additive ((𝔸f H)ˣ ⧸ (principalIdele.range ⊔ V)) ⧸
        rayNorm (galoisClassRep realBase H) V c) = 0 := by
  intro Θ V
  rw [full_rayClass_inverseClassTheta_quotient_eq_zero_of_signed (E := E) b q z p h θ hpair x,
    TensorProduct.tmul_zero]

#print axioms full_rayClass_inverseClassTheta_quotient_eq_zero_of_signed
#print axioms full_rayClass_inverseClassTheta_tmul_eq_zero_of_signed
#print axioms full_rayClass_inverseClassTheta_awayTwo_tmul_eq_zero_of_signed

end FullRayTransport

end ActualLayer

#print axioms sum_single_eq_one_add_mul_of_involution
#print axioms sum_smul_of_eq_one_add_mul_of_involution
#print axioms smul_mem_normImage_of_eq_one_add_mul
#print axioms one_tmul_quotient_eq_zero_of_mem_normImage

end New.OddPart.RitterWeiss.Tate
