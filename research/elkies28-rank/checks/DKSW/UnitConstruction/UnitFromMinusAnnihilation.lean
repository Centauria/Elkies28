import UnitDivisorSupport

/-!
# From genuine minus-class annihilation to the DKSW unit

This file composes the exact principal correction on the transported
fractional-ideal module with the unit construction. The input (9) uses the
actual two-stage class/minus quotient; the output retains the original smooth
`z`, the correction `a`, equation (10), and the constructed `u = z/cz`.
-/

noncomputable section
open IsDedekindDomain NumberField WithZero
open scoped nonZeroDivisors MonoidAlgebra

namespace DKSW.IdealDivisorBridge
open New New.BrumerStark

section ActualIdealModule

variable {H : Type*} [Field H] [NumberField H]
  {G : Type*} [CommGroup G] [MulSemiringAction G H]
  (T : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G T]
attribute [local instance] fractionalIdealGroupModule

/-- The actual minus-class equation (9), on the group-action principal
submodule, yields an original smooth generator, equation (10), and the unit
with its ideal equation (11) and all local shape conclusions. -/
theorem exists_smoothUnit_of_group_minusAnnihilation
    (c : G) (hc : c * c = 1)
    (hcplx : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = star (φ x))
    (δ : MonoidAlgebra ℤ G)
    (x : fractionalIdealsOff (R := 𝓞 H) (K := H) T)
    (h9 : let cR := MonoidAlgebra.of ℤ G c
      let P := principalSubmoduleOfGroupAction (G := G) T
      letI := (DKSW.QuotientLift.correction_torsionSet
        (N := DKSW.QuotientLift.ClassModule P) cR).hasSMul
      letI := (DKSW.QuotientLift.correction_torsionSet
        (N := DKSW.QuotientLift.ClassModule P) cR).module
      (Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR) δ) •
        (Submodule.Quotient.mk
          (Submodule.Quotient.mk x : DKSW.QuotientLift.ClassModule P) :
            DKSW.QuotientLift.MinusClass cR P) = 0) :
    ∃ z : New.BrumerStark.smoothUnits H T,
      ∃ a : fractionalIdealsOff (R := 𝓞 H) (K := H) T,
      ∃ u : New.BrumerStark.smoothUnits H T,
        δ • x = (principalIdealOff H T z :
          fractionalIdealsOff (R := 𝓞 H) (K := H) T) +
            (1 + MonoidAlgebra.of ℤ G c) • a ∧
        u = z / smoothAct T c z ∧
        principalIdealOff H T u = ((1 - MonoidAlgebra.of ℤ G c) * δ) • x ∧
        (∀ w : HeightOneSpectrum (𝓞 H),
          -(w.valuation H (((u : Hˣ) : H))).log =
            (idealDivisorOff H T (((1 - MonoidAlgebra.of ℤ G c) * δ) • x)).1 w) ∧
        (∀ φ : H →+* ℂ, ‖φ (((u : Hˣ) : H))‖ = 1) ∧
        (∀ w ∈ T, w.valuation H ((((u : Hˣ) : H)) - 1) < 1) := by
  let cR := MonoidAlgebra.of ℤ G c
  let P := principalSubmoduleOfGroupAction (G := G) T
  letI := (DKSW.QuotientLift.correction_torsionSet
    (N := DKSW.QuotientLift.ClassModule P) cR).hasSMul
  letI := (DKSW.QuotientLift.correction_torsionSet
    (N := DKSW.QuotientLift.ClassModule P) cR).module
  obtain ⟨z, a, h10⟩ := exists_smooth_principal_correction_of_minus_annihilation
    H T (MonoidAlgebra ℤ G)
    (fun r _ hI => principalIdealDivisors_group_smul_mem T r hI) cR δ x h9
  obtain ⟨u, hu, hideal, hread, hnorm, hcong⟩ :=
    exists_smoothUnit_of_principalCorrection T c hc hcplx δ x a z h10
  exact ⟨z, a, u, h10, hu, hideal, hread, hnorm, hcong⟩

end ActualIdealModule

section DyadicLayer

open New.OddPart New.OddPart.SelmerLayer New.OddPart.RitterWeiss.Tate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
attribute [local instance] layerBaseAlgebra ribetLayerCommGroup
variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "GAL" => RibetLayerGroup 2 E b
local notation "T" => layerPlacesAbove 2 E b q
local instance : StablePrimes GAL T :=
  DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q
attribute [local instance] fractionalIdealGroupModule

/-- Literal dyadic-layer version. No Fitting hypothesis or desired unit is
present; only the source annihilation (9) on the actual ideal module remains. -/
theorem layer_exists_smoothUnit_of_group_minusAnnihilation
    (δ : MonoidAlgebra ℤ GAL)
    (x : fractionalIdealsOff (R := 𝓞 H) (K := H) T)
    (h9 : let cR := MonoidAlgebra.of ℤ GAL (layerConjugation 2 E b)
      let P := principalSubmoduleOfGroupAction (G := GAL) T
      letI := (DKSW.QuotientLift.correction_torsionSet
        (N := DKSW.QuotientLift.ClassModule P) cR).hasSMul
      letI := (DKSW.QuotientLift.correction_torsionSet
        (N := DKSW.QuotientLift.ClassModule P) cR).module
      (Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR) δ) •
        (Submodule.Quotient.mk
          (Submodule.Quotient.mk x : DKSW.QuotientLift.ClassModule P) :
            DKSW.QuotientLift.MinusClass cR P) = 0) :
    ∃ z : New.BrumerStark.smoothUnits H T,
      ∃ a : fractionalIdealsOff (R := 𝓞 H) (K := H) T,
      ∃ u : New.BrumerStark.smoothUnits H T,
        δ • x = (principalIdealOff H T z :
          fractionalIdealsOff (R := 𝓞 H) (K := H) T) +
            (1 + MonoidAlgebra.of ℤ GAL (layerConjugation 2 E b)) • a ∧
        u = z / smoothAct T (layerConjugation 2 E b) z ∧
        principalIdealOff H T u =
          ((1 - MonoidAlgebra.of ℤ GAL (layerConjugation 2 E b)) * δ) • x ∧
        (∀ w : HeightOneSpectrum (𝓞 H),
          -(w.valuation H (((u : Hˣ) : H))).log =
            (idealDivisorOff H T
              (((1 - MonoidAlgebra.of ℤ GAL (layerConjugation 2 E b)) * δ) • x)).1 w) ∧
        (∀ φ : H →+* ℂ, ‖φ (((u : Hˣ) : H))‖ = 1) ∧
        (∀ w ∈ T, w.valuation H ((((u : Hˣ) : H)) - 1) < 1) := by
  apply exists_smoothUnit_of_group_minusAnnihilation T (layerConjugation 2 E b)
    (layerConj_sq b) (fun φ x => ?_) δ x h9
  exact twistAutLayerField_star_complexEmbedding b φ x

end DyadicLayer

#print axioms exists_smoothUnit_of_group_minusAnnihilation
#print axioms layer_exists_smoothUnit_of_group_minusAnnihilation

end DKSW.IdealDivisorBridge
