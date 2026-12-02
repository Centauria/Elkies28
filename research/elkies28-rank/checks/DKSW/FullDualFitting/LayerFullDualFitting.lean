import MinusInvolution

/-!
# A full-dual Fitting producer on the actual DKSW ray-class layer

A square presentation of the original, covariant integral ray-class module
transposes to the full contragredient.  Consequently a covariant Fitting member
on that module produces exactly the involuted full-dual premise consumed by
`DKSW.AwayTwo.Layer.one_tmul_fullRayClass_of_dk13`.
-/

noncomputable section

set_option quotPrecheck false

open NumberField
open scoped MonoidAlgebra TensorProduct

namespace DKSW.FullDualFitting.Layer

open New New.OddPart New.OddPart.SelmerLayer New.BrumerStark
open New.OddPart.RitterWeiss.Tate
open DKSW.AwayTwo DKSW.AwayTwo.Layer

variable {ℓ b : ℕ} [ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω]

attribute [local instance] layerBaseAlgebra ribetLayerCommGroup

local notation "F" => maximalRealSubfield E
local notation "H" => layerField ℓ E b
local notation "G" => RibetLayerGroup ℓ E b
local notation "c" => layerConjugation ℓ E b
local notation "K₂" => Localization.Away (2 : ℤ)

local notation "M" q => (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModule
local notation "V" q => (contragredient (D := G) (N := (M q))).asModule
local notation "R" => minusGroupRing K₂ G c

local instance : Fintype G := Fintype.ofFinite G
local instance : DecidableEq G := Classical.decEq _
local instance : Algebra ℤ[G] R := minusScalarAlgebra K₂ c

/-- **Exact full-dual Strong-Brumer–Stark/Fitting premise from a covariant
square-presented member on the actual ray classes.**  The exponent is the
genuine finite-module exponent; no bounded character quotient is used. -/
theorem mem_fitt_fullRayDual_of_mem_fitt_fullRayClass_of_square (q : FinPlace F)
    {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ[G])
    (e : (M q) ≃ₗ[ℤ[G]] ((ι → ℤ[G]) ⧸ LinearMap.range A.toLin'))
    [Module.Finite R (R ⊗[ℤ[G]] (M q))] [Module.Finite R (R ⊗[ℤ[G]] (V q))]
    (θ : ℤ[G])
    (hθ : algebraMap ℤ[G] R θ ∈ New.Selmer.fitt R (R ⊗[ℤ[G]] (M q))) :
    algebraMap ℤ[G] R (groupRingInvolution ℤ G θ) ∈
      New.Selmer.fitt R (R ⊗[ℤ[G]] (V q)) := by
  letI : Finite (DKSW.AwayTwo.Layer.DKRayClass (ℓ := ℓ) (b := b) q) :=
    finite_brumerStark_rayClassGroup (finite_layerPlacesAbove (E := E) b q)
  letI : Finite (M q) := Finite.of_equiv _
    (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv.toEquiv.symm
  letI : Finite (V q) := Finite.of_equiv _
    (contragredient (D := G) (N := (M q))).asModuleEquiv.toEquiv.symm
  letI : Module.Finite ℤ[G] (M q) := Module.Finite.of_finite
  letI : Module.Finite ℤ[G] (V q) := Module.Finite.of_finite
  exact DKSW.FullDualFitting.mem_fitt_minus_contragredient_involution_of_mem_fitt_minus_of_square
    (AddMonoid.exponent ((M q))) AddMonoid.exponent_nsmul_eq_zero A e K₂ c
    (layerConj_sq b) θ hθ

/-- The same input closes AwayTwo's actual arithmetic tensor-zero conclusion.
This is a conditional square-presentation component, not the unconditional
Strong Brumer–Stark theorem and not a proof of `DKSWDyadicUnits`. -/
theorem one_tmul_fullRayClass_of_covariant_fitt_square (q : FinPlace F)
    {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ[G])
    (e : (M q) ≃ₗ[ℤ[G]] ((ι → ℤ[G]) ⧸ LinearMap.range A.toLin'))
    [Module.Finite R (R ⊗[ℤ[G]] (M q))] [Module.Finite R (R ⊗[ℤ[G]] (V q))]
    (θ : ℤ[G])
    (hθ : algebraMap ℤ[G] R θ ∈ New.Selmer.fitt R (R ⊗[ℤ[G]] (M q))
    ) (x : (M q)) :
    (1 : K₂) ⊗ₜ[ℤ] (Submodule.Quotient.mk (θ • x) : (M q) ⧸ normImage c (M q)) = 0 := by
  letI : Finite (DKSW.AwayTwo.Layer.DKRayClass (ℓ := ℓ) (b := b) q) :=
    finite_brumerStark_rayClassGroup (finite_layerPlacesAbove (E := E) b q)
  letI : Finite (M q) := Finite.of_equiv _
    (fullRayClassRepresentation (ℓ := ℓ) (b := b) q).asModuleEquiv.toEquiv.symm
  letI : Finite (V q) := Finite.of_equiv _
    (contragredient (D := G) (N := (M q))).asModuleEquiv.toEquiv.symm
  letI : Module.Finite ℤ[G] (M q) := Module.Finite.of_finite
  letI : Module.Finite ℤ[G] (V q) := Module.Finite.of_finite
  apply one_tmul_fullRayClass_of_dk13 q θ
    (mem_fitt_fullRayDual_of_mem_fitt_fullRayClass_of_square q A e θ hθ) x

end DKSW.FullDualFitting.Layer
