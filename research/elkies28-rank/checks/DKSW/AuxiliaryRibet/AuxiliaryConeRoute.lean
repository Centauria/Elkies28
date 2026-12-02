import New.Congruences.FirstOrder.CyclicLayerRibetIndex

/-! # Auxiliary-only Ribet input for the actual cyclic cone -/

noncomputable section

namespace New.OddPart.SelmerLayer.LayerRibetDatum

open New NumberField ERH.DKRibet New.BrumerStark New.OddPart.RitterWeiss LinearMap Matrix _root_.Module
open scoped TensorProduct MonoidAlgebra New.OddPart.RitterWeiss.Tate.DiscreteCoefficients

variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
  (D : LayerRibetDatum (p := p) (E := E) (b := b)) (M : D.Presentation)

local notation "LayerGroup" => MonoidHom.range (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ b))
local notation "J" => D.nonzeroOrbits M
private local instance : Fintype J := Fintype.ofFinite J
local notation "F₀" => maximalRealSubfield E
attribute [local instance] ribetLayerCommGroup
local notation "H" => layerTamePart (p := p) (E := E) (b := b)
local notation "family" => CyclicRoster.splitCharacter D.cyclic J
local notation "full" => RingHom.comp (CyclicRoster.extendSplit D.cyclic J)
  (CyclicRoster.project D.cyclic J)
local notation "C" => CyclicRoster.SplitCoeff ℤ_[p] (PadicAlgCl p) D.generator
local notation "inc" => AlgHom.toRingHom (Subalgebra.val C)
local notation "onFibre" => fun c ↦ RingHom.comp (restrictTame H family c) full
attribute [local instance] layerRealAlgebra
private local instance : Fintype H := Fintype.ofFinite _
private local instance (c : TameCharacter H family) : Fintype (D.fibre M c) := Fintype.ofFinite _

/-- On the actual cyclic-layer cone, auxiliary Frobenius representations and
ordinary local flags suffice for the integral determinant/Stickelberger ideal
equality.  No target global representation, target ordinary provision, or target
irreducibility provision occurs in the hypotheses. -/
theorem ideal_eq_of_cone_auxiliary (A : D.ConeArithmetic M)
    (weights : ∀ (c : TameCharacter H family) (hu : ¬IsUnit ((onFibre c) M.theta)),
      ∃ k, 2 < k ∧ (p^(A.hecke c hu).choose).totient ∣ k - 1 ∧
        New.BrumerStark.OrdinaryFamily.ordinaryCuspidalCongruence inc A.embedding A.rayLevel.ray
          (D.hilbertResidual M c) (D.hilbertCharacters M c) p k)
    (aux : StabilizedAuxiliaryInput F₀ p) :
    Ideal.span {M.matrix.det} = Ideal.span {M.theta} :=
  D.ideal_eq_of_cone_weights M A weights aux.attachment

/-- Cofinal cusp congruences already determine the cofinal weights required by
`integralIndexOfCone`.  Thus the only global Galois attachment needed alongside
`A.hecke` and `D.tameCusps` is the target-free auxiliary package. -/
theorem ideal_eq_of_cone_cusps_auxiliary (A : D.ConeArithmetic M)
    (cusps : D.tameCusps M A.embedding A.rayLevel)
    (aux : StabilizedAuxiliaryInput F₀ p) :
    Ideal.span {M.matrix.det} = Ideal.span {M.theta} := by
  apply (D.integralIndexOfCone M A).ideal_eq_of_attachment _ aux.attachment
  exact (D.integralIndexOfCone_cusp M A).2 cusps

#print axioms ideal_eq_of_cone_auxiliary
#print axioms ideal_eq_of_cone_cusps_auxiliary

end New.OddPart.SelmerLayer.LayerRibetDatum
end
