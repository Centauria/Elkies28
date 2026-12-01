import DirectMinusAnnihilation
import New.Congruences.FirstOrder.DyadicSaturation

/-!
# Signed coefficient symmetry at a completely split place

This file isolates the analytic input needed by the direct integral
annihilation theorem.  The initial prepared cache lacked `DyadicSaturation`;
an external build later produced it.  Its inclusion in `replay.sh` is only a
request for a direct build and axiom audit: an imported `.olean` alone is not
taken as checked evidence for this file.
-/

noncomputable section

namespace New.OddPart.DyadicSaturation

open NumberField New New.OddPart New.BrumerStark New.Selmer
open scoped Classical

section PhysicalStage

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
  (P : Parameters k) (s b : ℕ) {ℓ : ℕ} [ThePrime ℓ]
local notation "E" => P.E s
local notation "F" => maximalRealSubfield E
local notation "U" => layerPlusSubgroup ℓ E b
local notation "Q" => Gal(Ω/F) ⧸ OpenSubgroup.toSubgroup U
local notation "L" => (ZMod (ℓ ^ b))ˣ × ℤˣ

/-- A completely split place makes the smoothed coefficients equal on the two
signed labels.  This is the mathematically weak input consumed by the explicit
`(1 + c)` factorization; it is not an annihilation or unit hypothesis. -/
theorem signedCoefficients_eq_of_split
    (v : FinPlace F) (hv : (ℓ : 𝓞 F) ∈ v.asIdeal)
    (hsplit : decompGroup Gal(Ω/F) (placeOver v) ≤ (U).toSubgroup)
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {q : FinPlace F} {a : L}
    (h₁ : (a.1 : ZMod (ℓ ^ b)) = (q.q : ZMod (ℓ ^ b)))
    (h₂ : (a.2 : ℤ) = η q.asIdeal)
    {values : L → ℂ} (hvalues : ∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (values p))
    {θ : L → ℤ} (hθ : ∀ p, (θ p : ℂ) = values p - q.q * values (p * a⁻¹))
    (u : (ZMod (ℓ ^ b))ˣ) : θ (u, 1) = θ (-u, -1) := by
  classical
  by_cases hu : ∃ g : Gal(Ω/E), cyclotomicCharMod Ω (ℓ ^ b) g = u
  · obtain ⟨g, hg⟩ := hu
    let y : Q := QuotientGroup.mk (toGalPlus E g)
    have hy : layerPlusEmb ℓ E b y = (u, 1) := by
      simp [y, layerPlusEmb_mk, layerPlusHom_toGalPlus, layerClass, hg]
    have hc : layerPlusEmb ℓ E b (y * layerPlusConj ℓ E b) = (-u, -1) := by
      simp [hy, layerPlusConj, layerPlusEmb_mk, layerPlusHom_conjPlus]
    have eq := coefficients_eq_of_split P s b v hv hsplit hη h₁ h₂ hvalues hθ
      y (y * layerPlusConj ℓ E b)
    simpa only [hy, hc] using eq
  · have bound := theta_eq_zero_of_not_exists_layerClass hη h₁ h₂ hvalues hθ
    have hp : θ (u, 1) = 0 := bound _ (by
      rintro ⟨g, e, he⟩
      cases e <;> simp [layerClass, Prod.ext_iff] at he
      exact hu ⟨g, he⟩)
    have hn : θ (-u, -1) = 0 := bound _ (by
      rintro ⟨g, e, he⟩
      cases e <;> simp [layerClass, Prod.ext_iff] at he
      exact hu ⟨g, he⟩)
    rw [hp, hn]

private theorem fixedCyclotomic_of_primitive {n : ℕ} [NeZero n] {y : E}
    (hy : IsPrimitiveRoot y n) (g : Gal(Ω/E)) :
    cyclotomicCharMod Ω n (toGalPlus E g) = 1 := by
  apply Units.ext
  have h := cyclotomicCharMod_eq_of_isPrimitiveRoot (g := toGalPlus E g) (a := 1)
    (hy.map_of_injective (algebraMap E Ω).injective)
    (by rw [pow_one]; exact g.commutes y)
  simpa using h

private theorem range_toGalPlus_le_layer_of_primitive {y : E}
    (hy : IsPrimitiveRoot y (ℓ ^ b)) : (toGalPlus E).range ≤ (U).toSubgroup := by
  rintro _ ⟨g, rfl⟩
  change layerPlusHom ℓ E b (toGalPlus E g) = 1
  exact Prod.ext (fixedCyclotomic_of_primitive P s hy g)
    ((galPlusSignChar_eq_one_iff _).mpr ⟨g, rfl⟩)

end PhysicalStage

section DyadicFullRay

open New.OddPart.RitterWeiss.Tate New.OddPart.SelmerLayer
open scoped NumberField.AdeleRing TensorProduct DiscreteCoefficients

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
  (P : Parameters k) (s b : ℕ) {ℓ : ℕ}
local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩
attribute [local instance] layerBaseAlgebra ribetLayerCommGroup
local notation "stage" => P.E s
local notation "realBase" => maximalRealSubfield stage
local notation "H" => layerField 2 stage b
local notation "G" => H ≃ₐ[realBase] H
local notation "L" => (ZMod (2 ^ b))ˣ × ℤˣ
local notation "w" => layerRealPlace (ℓ := 2) (E := stage) b
local notation "c" => layerAction (ℓ := 2) b (1 : Gal(Ω / stage)) true

/-- Full integral ray-minus annihilation at a completely split dyadic place.
The only arithmetic input is the splitting and the literal smoothed
Stickelberger data; no Fitting membership, h9, or unit is assumed. -/
theorem full_rayClass_inverseClassTheta_quotient_eq_zero_of_split
    (v q : FinPlace realBase) (hv : (2 : 𝓞 realBase) ∈ v.asIdeal)
    (hsplit : decompGroup Gal(Ω/realBase) (placeOver v) ≤
      (layerPlusSubgroup 2 stage b).toSubgroup)
    {η : Ideal (𝓞 realBase) →* ℤ} (hη : IsRelSymbol 2 stage η)
    {a : L}
    (h₁ : (a.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)))
    (h₂ : (a.2 : ℤ) = η q.asIdeal)
    {values : L → ℂ} (hvalues : ∀ p, IsDirichletValue (classCoeff 2 η b p) 0 (values p))
    {θ : L → ℤ} (hθ : ∀ p, (θ p : ℂ) = values p - q.q * values (p * a⁻¹))
    (z : New.Z2 (galoisClassRep realBase H))
    (p : New.Z2 (localRep (F := realBase) (Sum.inr w)))
    (h : CompatibleClasses p z (subgroupIncl (archDecomposition realBase w))
      (placeIntertwiner (.inr w)))
    (x : (galoisClassRep realBase H).asModule) :
    let Θ := inverseClassTheta (E := stage) b θ
    let V := rayUnits (K := H) q
    (Submodule.Quotient.mk
      ((New.OddPart.RitterWeiss.finiteRayProjection H V).toAdditive
        ((galoisClassRep realBase H).asModuleEquiv (Θ • x))) :
      Additive ((𝔸f H)ˣ ⧸ (principalIdele.range ⊔ V)) ⧸
        rayNorm (galoisClassRep realBase H) V c) = 0 := by
  letI : IsGalois realBase H := isGalois_layer_over_real (ℓ := 2) (E := stage) b
  exact full_rayClass_inverseClassTheta_quotient_eq_zero_of_signed (E := stage) b q z p h θ
    (signedCoefficients_eq_of_split P s b v hv hsplit hη h₁ h₂ hvalues hθ) x

/-- Saturation produces an actual completely split dyadic place. -/
theorem exists_split_dyadic_of_saturated (hd : 2 ^ b ∣ P.q₁ s) :
    ∃ v : FinPlace realBase, (2 : 𝓞 realBase) ∈ v.asIdeal ∧
      decompGroup Gal(Ω/realBase) (placeOver v) ≤
        (layerPlusSubgroup 2 stage b).toSubgroup := by
  obtain ⟨d, hd⟩ := exists_eq_mul_left_of_dvd hd
  have hy := (Parameters.isPrimitiveRoot_zeta (P := P) (s := s)).pow (NeZero.pos _) hd
  obtain ⟨v, hv⟩ := FinPlace.exists_natCast_mem realBase 2
  exact ⟨v, hv, (dyadic_decomp_le_relative P s v hv).trans
    (range_toGalPlus_le_layer_of_primitive P s b hy)⟩

/-- Full integral ray-minus annihilation on every saturated physical layer. -/
theorem full_rayClass_inverseClassTheta_quotient_eq_zero_of_saturated
    (hd : 2 ^ b ∣ P.q₁ s) (q : FinPlace realBase)
    {η : Ideal (𝓞 realBase) →* ℤ} (hη : IsRelSymbol 2 stage η)
    {a : L}
    (h₁ : (a.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)))
    (h₂ : (a.2 : ℤ) = η q.asIdeal)
    {values : L → ℂ} (hvalues : ∀ p, IsDirichletValue (classCoeff 2 η b p) 0 (values p))
    {θ : L → ℤ} (hθ : ∀ p, (θ p : ℂ) = values p - q.q * values (p * a⁻¹))
    (z : New.Z2 (galoisClassRep realBase H))
    (p : New.Z2 (localRep (F := realBase) (Sum.inr w)))
    (h : CompatibleClasses p z (subgroupIncl (archDecomposition realBase w))
      (placeIntertwiner (.inr w)))
    (x : (galoisClassRep realBase H).asModule) :
    let Θ := inverseClassTheta (E := stage) b θ
    let V := rayUnits (K := H) q
    (Submodule.Quotient.mk
      ((New.OddPart.RitterWeiss.finiteRayProjection H V).toAdditive
        ((galoisClassRep realBase H).asModuleEquiv (Θ • x))) :
      Additive ((𝔸f H)ˣ ⧸ (principalIdele.range ⊔ V)) ⧸
        rayNorm (galoisClassRep realBase H) V c) = 0 := by
  obtain ⟨v, hv, hsplit⟩ := exists_split_dyadic_of_saturated P s b hd
  exact full_rayClass_inverseClassTheta_quotient_eq_zero_of_split P s b v q hv hsplit
    hη h₁ h₂ hvalues hθ z p h x

#print axioms New.OddPart.DyadicSaturation.signedCoefficients_eq_of_split
#print axioms New.OddPart.DyadicSaturation.full_rayClass_inverseClassTheta_quotient_eq_zero_of_split
#print axioms New.OddPart.DyadicSaturation.exists_split_dyadic_of_saturated
#print axioms New.OddPart.DyadicSaturation.full_rayClass_inverseClassTheta_quotient_eq_zero_of_saturated

end DyadicFullRay

end New.OddPart.DyadicSaturation
