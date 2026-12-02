import ClassicalAuxiliaryInput
import Lib.General.Algebra.FittingIdealTensor
import New.LiteratureInputs.BrumerStarkTheta

/-!
# Covariant group-ring Fitting members on the actual layer Selmer module

The cyclic presentation producer gives membership modulo `X ^ order - 1`.
This file maps that statement through the quotient presentation of the cyclic
 group ring. The result is a genuine covariant Fitting member on the actual
base-changed Selmer module, with no split-layer or odd-prime hypothesis.
-/

noncomputable section

namespace DKSW.CovariantFitting

open New Polynomial NumberField New.BrumerStark New.OddPart
open New.OddPart.SelmerLayer
open scoped MonoidAlgebra TensorProduct

variable {R R' M : Type} [CommRing R] [CommRing R'] [Algebra R R']
  [AddCommGroup M] [Module R M]

/-- Map a Fitting member modulo the kernel of a coefficient map to the actual
base-changed module. No flatness, cancellation, or square presentation is
needed: this is precisely `fitt_baseChange` and additivity of the map. -/
theorem mem_fitt_baseChange_of_mem_sup_ker (f : R →+* R')
    [Module.Finite R M] [Module.Finite R' (R' ⊗[R] M)]
    (hf : algebraMap R R' = f) {x : R}
    (hx : x ∈ New.Selmer.fitt R M ⊔ RingHom.ker f) :
    f x ∈ New.Selmer.fitt R' (R' ⊗[R] M) := by
  rw [New.Selmer.fitt_baseChange, hf]
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add, RingHom.mem_ker.1 hz, add_zero]
  exact Ideal.mem_map_of_mem f hy

end DKSW.CovariantFitting

namespace New.OddPart.SelmerLayer.LayerRibetDatum

open New Polynomial NumberField New.BrumerStark New.OddPart
open New.OddPart.SelmerLayer ERH.DKRibet New.OddPart.RitterWeiss.Tate
open scoped MonoidAlgebra TensorProduct

variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω]
  (D : LayerRibetDatum (p := p) (E := E) (b := b)) (M : D.Presentation)

local notation "Cyc" => MonoidHom.range
  (cyclotomicCharMod (Γ := Gal(Ω / E)) Ω (p ^ b))
local notation "B" => MonoidAlgebra ℤ_[p] Cyc

/-- **Covariant group-ring member from classical ordinary auxiliary data.**
The module is the actual `D.selmer`, base changed from `ℤ_[p][X]` along the
surjection `X ↦ D.generator`; the element is the actual sharp integral
Stickelberger element `D.thetaSharp`. The cone arithmetic, cusp congruences
and auxiliary ordinary families remain hypotheses, as in R44. -/
theorem thetaSharp_mem_fitt_groupRing_baseChange_of_classical
    (A : D.ConeArithmetic M)
    (cusps : D.tameCusps M A.embedding A.rayLevel)
    (G : StabilizedClassicalInput (maximalRealSubfield E) p) :
    letI : Algebra ℤ_[p][X] B := (New.Selmer.evalGen ℤ_[p] D.generator).toAlgebra
    D.thetaSharp ∈ New.Selmer.fitt B (B ⊗[ℤ_[p][X]] D.selmer) := by
  letI : Algebra ℤ_[p][X] B := (New.Selmer.evalGen ℤ_[p] D.generator).toAlgebra
  letI : Module.Finite B (B ⊗[ℤ_[p][X]] D.selmer) := inferInstance
  rw [← D.eval_polynomial]
  refine DKSW.CovariantFitting.mem_fitt_baseChange_of_mem_sup_ker
    (R := ℤ_[p][X]) (R' := B) (M := D.selmer) (x := D.polynomial)
    (f := New.Selmer.evalGen ℤ_[p] D.generator) rfl ?_
  rw [New.Selmer.ker_evalGen D.positive D.order_generator]
  exact D.polynomial_mem_fitt_of_classical M A cusps G

attribute [local instance] ribetLayerCommGroup layerBaseAlgebra

local notation "GalH" => RibetLayerGroup p E b
local notation "conjH" => layerConjugation p E b
local notation "Rminus" => minusGroupRing ℤ_[p] GalH conjH
local notation "minusEquiv" => minusGroupRingLayerEquivCyc
  (ℓ := p) (E := E) ℤ_[p] b

/-- The quotient presentation of the Selmer coefficient action, transported to
the actual full-layer dyadic-minus ring. -/
noncomputable def selmerCoefficientMap : ℤ_[p][X] →+* Rminus :=
  (minusEquiv).symm.toRingHom.comp (New.Selmer.evalGen ℤ_[p] D.generator)

@[simp] theorem selmerCoefficientMap_polynomial :
    D.selmerCoefficientMap D.polynomial = (minusEquiv).symm D.thetaSharp := by
  change (minusEquiv).symm (New.Selmer.evalGen ℤ_[p] D.generator D.polynomial) = _
  rw [D.eval_polynomial]

/-- The transported coefficient map has exactly the original cyclicity kernel. -/
theorem ker_selmerCoefficientMap :
    RingHom.ker D.selmerCoefficientMap =
      Ideal.span {(X ^ D.order - 1 : ℤ_[p][X])} := by
  unfold selmerCoefficientMap
  rw [RingHom.ker_comp_of_injective _ (minusEquiv).symm.injective,
    New.Selmer.ker_evalGen D.positive D.order_generator]

/-- The same covariant member in cyclotomic coordinates is the precisely
involuted integral DK class word.  No equality with the uninvoluted word is
asserted. -/
theorem selmerCoefficientMap_polynomial_eq_inv_dkClassWord [HasUnitSubStar E] :
    letI : Algebra ℤ[GalH] Rminus := minusScalarAlgebra ℤ_[p] conjH
    D.selmerCoefficientMap D.polynomial =
      algebraMap ℤ[GalH] Rminus
        (groupRingInvolution ℤ GalH (ERH.LiteratureInputs.dkClassWord D)) := by
  letI : Algebra ℤ[GalH] Rminus := minusScalarAlgebra ℤ_[p] conjH
  apply (minusEquiv).injective
  rw [D.selmerCoefficientMap_polynomial]
  rw [(minusEquiv).apply_symm_apply, ← D.eval_polynomial]
  exact (ERH.LiteratureInputs.dkClassWord_full_depletion D).2.symm

/-- **Full-layer covariant Fitting member from the generalized-Ribet inputs.**
This is on the actual Selmer module base changed along
`selmerCoefficientMap`, not on an invented ray-class module. -/
theorem inv_dkClassWord_mem_fitt_fullMinusRing_baseChange_of_classical
    [HasUnitSubStar E] (A : D.ConeArithmetic M)
    (cusps : D.tameCusps M A.embedding A.rayLevel)
    (G : StabilizedClassicalInput (maximalRealSubfield E) p) :
    letI : Algebra ℤ_[p][X] Rminus := D.selmerCoefficientMap.toAlgebra
    letI : Algebra ℤ[GalH] Rminus := minusScalarAlgebra ℤ_[p] conjH
    algebraMap ℤ[GalH] Rminus
      (groupRingInvolution ℤ GalH (ERH.LiteratureInputs.dkClassWord D)) ∈
        New.Selmer.fitt Rminus (Rminus ⊗[ℤ_[p][X]] D.selmer) := by
  letI : Algebra ℤ_[p][X] Rminus := D.selmerCoefficientMap.toAlgebra
  letI : Algebra ℤ[GalH] Rminus := minusScalarAlgebra ℤ_[p] conjH
  letI : Module.Finite Rminus (Rminus ⊗[ℤ_[p][X]] D.selmer) := inferInstance
  rw [← D.selmerCoefficientMap_polynomial_eq_inv_dkClassWord]
  refine DKSW.CovariantFitting.mem_fitt_baseChange_of_mem_sup_ker
    (R := ℤ_[p][X]) (R' := Rminus) (M := D.selmer) (x := D.polynomial)
    (f := D.selmerCoefficientMap) rfl ?_
  rw [D.ker_selmerCoefficientMap]
  exact D.polynomial_mem_fitt_of_classical M A cusps G

#print axioms DKSW.CovariantFitting.mem_fitt_baseChange_of_mem_sup_ker
#print axioms thetaSharp_mem_fitt_groupRing_baseChange_of_classical
#print axioms selmerCoefficientMap
#print axioms selmerCoefficientMap_polynomial
#print axioms ker_selmerCoefficientMap
#print axioms selmerCoefficientMap_polynomial_eq_inv_dkClassWord
#print axioms inv_dkClassWord_mem_fitt_fullMinusRing_baseChange_of_classical

end New.OddPart.SelmerLayer.LayerRibetDatum

namespace New.OddPart.SelmerLayer.LayerRibetDatum

open New Polynomial NumberField New.BrumerStark New.OddPart
open New.OddPart.SelmerLayer New.OddPart.RitterWeiss.Tate
open scoped MonoidAlgebra

local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
attribute [local instance] ribetLayerCommGroup layerBaseAlgebra

variable {b : ℕ} {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω]
  (D : LayerRibetDatum (p := 2) (E := E) (b := b))

local notation "Cyc₂" => MonoidHom.range
  (cyclotomicCharMod (Γ := Gal(Ω / E)) Ω (2 ^ b))
local notation "GalH₂" => RibetLayerGroup 2 E b
local notation "conjH₂" => layerConjugation 2 E b
local notation "Rminus₂" => minusGroupRing ℤ_[2] GalH₂ conjH₂
local notation "minusEquiv₂" => minusGroupRingLayerEquivCyc
  (ℓ := 2) (E := E) ℤ_[2] b

/-- At the dyadic prime, the raw R40/R47 endpoint word maps to `thetaSharp#`,
whereas the generalized-Ribet polynomial above maps to `thetaSharp`.  This
compiled distinction prevents substituting one for the other. -/
theorem minusEquiv_inverseClassTheta_two :
    letI : Algebra ℤ[GalH₂] Rminus₂ := minusScalarAlgebra ℤ_[2] conjH₂
    let _ : Fintype Cyc₂ := Fintype.ofFinite _
    (minusEquiv₂) (algebraMap ℤ[GalH₂] Rminus₂
      (New.OddPart.RitterWeiss.Tate.inverseClassTheta (E := E) b D.coeff)) =
        groupRingInvolution ℤ_[2] Cyc₂ D.thetaSharp := by
  letI : Algebra ℤ[GalH₂] Rminus₂ := minusScalarAlgebra ℤ_[2] conjH₂
  let _ : Fintype Cyc₂ := Fintype.ofFinite _
  rw [New.OddPart.RitterWeiss.Tate.inverseClassTheta_eq_sum_galois]
  exact minusGroupRingLayerEquivCyc_sum_inv (ℓ := 2) (E := E) ℤ_[2] b D.coeff

#print axioms minusEquiv_inverseClassTheta_two

end New.OddPart.SelmerLayer.LayerRibetDatum
end
