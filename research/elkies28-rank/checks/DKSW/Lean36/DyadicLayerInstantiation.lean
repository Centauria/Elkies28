import New.Congruences.FirstOrder.RibetLayerMinus
import New.Congruences.FirstOrder.RitterWeissLayer
import ActionIdentity

/-!
# Literal dyadic smooth-unit stability on the Ritter--Weiss layer

The smoothing set is the actual `layerPlacesAbove 2 E b q`.  The action on
units is the source `New.BrumerStark.unitAct` for the underlying ring
automorphism.  Stability is supplied by `layerSmoothing_stable`, with the
finite-place action identified in `ActionIdentity`.
-/

noncomputable section

open IsDedekindDomain NumberField New.BrumerStark

namespace DKSW.LayerAction

open New New.OddPart New.OddPart.RitterWeiss.Tate New.OddPart.SelmerLayer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
attribute [local instance] layerBaseAlgebra

variable (b : ℕ)

private local instance : IsScalarTower (maximalRealSubfield E) E (layerField 2 E b) := by
  infer_instance

local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "GAL" => RibetLayerGroup 2 E b

/-- The inverse `primeAct` premise for every real-base algebra automorphism of
the actual dyadic layer, not just for conjugation. -/
theorem primeAct_inv_mem_layerPlacesAbove (q : FinPlace F)
    (g : GAL) (w : FinPlace H) (hw : w ∈ layerPlacesAbove 2 E b q) :
    primeAct (G := RingAut H) (g.toRingEquiv)⁻¹ w ∈ layerPlacesAbove 2 E b q := by
  rw [primeAct_ringEquiv_inv_eq_smul (fun _ _ => rfl)]
  exact layerSmoothing_stable (E := E) b q g⁻¹ w hw

/-- The literal stability premise for `SmoothUnitQuotient`, specialized to the
source complex conjugation. -/
theorem layerConjugation_primeAct_inv_mem_layerPlacesAbove
    (q : FinPlace F) :
    ∀ w ∈ layerPlacesAbove 2 E b q,
      primeAct (G := RingAut H) (layerConjugation 2 E b).toRingEquiv⁻¹ w ∈
        layerPlacesAbove 2 E b q :=
  fun w hw => primeAct_inv_mem_layerPlacesAbove b q (layerConjugation 2 E b) w hw

/-- Actual smooth-unit transport by dyadic-layer conjugation. -/
theorem layerConjugation_div_unitAct_mem_smoothUnits
    (q : FinPlace F) {z : Hˣ}
    (hz : z ∈ New.BrumerStark.smoothUnits H (layerPlacesAbove 2 E b q)) :
    z / unitAct (layerConjugation 2 E b).toRingEquiv z ∈
      New.BrumerStark.smoothUnits H (layerPlacesAbove 2 E b q) :=
  div_unitAct_mem_smoothUnits_of_stable (layerConjugation 2 E b).toRingEquiv
    (layerConjugation_primeAct_inv_mem_layerPlacesAbove b q) hz

/-- The valued nonarchimedean congruence at each actual smoothing place. -/
theorem layerConjugation_valuation_div_aut_sub_one_lt_one
    (q : FinPlace F) {z : Hˣ}
    (hz : z ∈ New.BrumerStark.smoothUnits H (layerPlacesAbove 2 E b q))
    (w : FinPlace H) (hw : w ∈ layerPlacesAbove 2 E b q) :
    w.valuation H ((z : H) / (layerConjugation 2 E b) (z : H) - 1) < 1 :=
  valuation_div_aut_sub_one_lt_one (layerConjugation 2 E b).toRingEquiv
    (layerConjugation_primeAct_inv_mem_layerPlacesAbove b q) hz w hw

/-- Full-group stability in the native action used by the divisor and
fractional-ideal modules. -/
noncomputable def stablePrimes_layerPlacesAbove (q : FinPlace F) :
    StablePrimes GAL (layerPlacesAbove 2 E b q) :=
  stablePrimes_of_galois_smul (fun _ _ => rfl) (layerPlacesAbove 2 E b q)
    (fun g w hw => layerSmoothing_stable (E := E) b q g w hw)

end DKSW.LayerAction

#print axioms DKSW.LayerAction.primeAct_inv_mem_layerPlacesAbove
#print axioms DKSW.LayerAction.layerConjugation_primeAct_inv_mem_layerPlacesAbove
#print axioms DKSW.LayerAction.layerConjugation_div_unitAct_mem_smoothUnits
#print axioms DKSW.LayerAction.layerConjugation_valuation_div_aut_sub_one_lt_one
#print axioms DKSW.LayerAction.stablePrimes_layerPlacesAbove
