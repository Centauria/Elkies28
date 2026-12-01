import ClassicalJacobiOrbit
import New.Congruences.FirstOrder.LayerClassDuality

/-!
# Jacobi values as units of the actual cyclotomic layer

The full-rational Galois formula for `IsJacobiFamily` puts `J x` in `Q(mu_M)`.
Consequently it belongs to the literal `layerField ℓ E b` whenever `M = ℓ ^ b`.
This file constructs that unit and proves its archimedean property.  The remaining
valuation/character dictionary is intentionally not assumed.
-/

namespace New.OddPart

open Int Finset NumberField IntermediateField AddChar MulChar AddMonoidHom QZ ZMod
  QuotientAddGroup HasEnoughRootsOfUnity Embeddings ComplexEmbedding ValuationSubring
  Cohomology NeZero Fact Ideal

variable {p c : ℕ} [hp : Fact p.Prime] {B : ClosurePlace}

/-- A Jacobi-family value at level `ℓ ^ b` belongs to the project's literal cyclotomic
layer `E(μ_(ℓ^b))`, not merely to the ambient algebraic closure. -/
lemma jacobi_mem_layerField {ℓ : ℕ} [New.ThePrime ℓ]
    (E : Type) [Field E] [NumberField E] [Algebra E Ω] (b : ℕ)
    {J : QZ → DiscreteUnits Ω} (hJ : IsJacobiFamily p B c (ℓ ^ b) J)
    {x : QZ} (hx : (ℓ ^ b) • x = 0) :
    (J x).toMul.val ∈ layerField ℓ E b := by
  change ∀ σ : layerKer ℓ E b, σ • (J x).toMul.val = (J x).toMul.val
  intro σ
  let τ : Gal(Ω/ℚ) := σ.1.restrictScalars ℚ
  have hchar : cyclotomicCharMod Ω (ℓ ^ b) τ = 1 := by
    have hE : cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ ^ b) σ.1 = 1 := σ.2
    exact (cyclotomicCharMod_eq_of_equivariant (j := RingHom.id Ω)
      (g := τ) (g' := σ.1) (fun _ ↦ rfl)).trans hE
  have hfix := galUnitsRep_jacobi_eq_of_cyclotomicCharMod_eq_one hJ hx τ hchar
  exact congrArg (fun y : DiscreteUnits Ω ↦ y.toMul.val) hfix

/-- The Jacobi value packaged as a nonzero element of the actual cyclotomic layer. -/
noncomputable def jacobiLayerUnit {ℓ : ℕ} [New.ThePrime ℓ]
    (E : Type) [Field E] [NumberField E] [Algebra E Ω] (b : ℕ)
    {J : QZ → DiscreteUnits Ω} (hJ : IsJacobiFamily p B c (ℓ ^ b) J)
    {x : QZ} (hx : (ℓ ^ b) • x = 0) : (layerField ℓ E b)ˣ :=
  Units.mk0 ⟨(J x).toMul.val, jacobi_mem_layerField E b hJ hx⟩ (by
    intro hzero
    exact (J x).toMul.ne_zero (congrArg Subtype.val hzero))

@[simp] lemma coe_jacobiLayerUnit {ℓ : ℕ} [New.ThePrime ℓ]
    (E : Type) [Field E] [NumberField E] [Algebra E Ω] (b : ℕ)
    {J : QZ → DiscreteUnits Ω} (hJ : IsJacobiFamily p B c (ℓ ^ b) J)
    {x : QZ} (hx : (ℓ ^ b) • x = 0) :
    (((jacobiLayerUnit E b hJ hx : layerField ℓ E b) : layerField ℓ E b) : Ω) =
      (J x).toMul.val := rfl

/-- Every complex embedding of the layer has absolute value one on the Jacobi unit. -/
lemma norm_jacobiLayerUnit {ℓ : ℕ} [New.ThePrime ℓ]
    (E : Type) [Field E] [NumberField E] [Algebra E Ω] (b : ℕ)
    {J : QZ → DiscreteUnits Ω} (hJ : IsJacobiFamily p B c (ℓ ^ b) J)
    {x : QZ} (hx : (ℓ ^ b) • x = 0) (φ : layerField ℓ E b →+* ℂ) :
    ‖φ (jacobiLayerUnit E b hJ hx : layerField ℓ E b)‖ = 1 := by
  rw [← lift_algebraMap_apply Ω φ]
  exact hJ.norm_eq_one hx _

/-- At a closure place where `p` is a unit, the corresponding valuation of the actual
layer unit is one.  This is the local calculation needed at every place away from the
selected rational prime. -/
lemma valuation_jacobiLayerUnit_eq_one {ℓ : ℕ} [New.ThePrime ℓ]
    (E : Type) [Field E] [NumberField E] [Algebra E Ω] (b : ℕ)
    {J : QZ → DiscreteUnits Ω} (hJ : IsJacobiFamily p B c (ℓ ^ b) J)
    {x : QZ} (hx : (ℓ ^ b) • x = 0) {A : ClosurePlace}
    {w : FinPlace (layerField ℓ E b)} (hA : IsPlaceOver A w)
    (hpA : A.valuation (p : Ω) = 1) :
    w.valuation (layerField ℓ E b) (jacobiLayerUnit E b hJ hx : layerField ℓ E b) = 1 := by
  rw [← hA.valuationVia_eq_one_iff]
  exact hJ.valuation_eq_one hx A hpA

end New.OddPart

#print axioms New.OddPart.jacobi_mem_layerField
#print axioms New.OddPart.jacobiLayerUnit
#print axioms New.OddPart.coe_jacobiLayerUnit
#print axioms New.OddPart.norm_jacobiLayerUnit
#print axioms New.OddPart.valuation_jacobiLayerUnit_eq_one
