import DyadicLayerInstantiation
import FractionalIdealAction

/-!
# The actual dyadic-layer principal correction in DKSW (10)--(11)

The module is the nonzero fractional ideals of `layerField 2 E b` coprime to
`layerPlacesAbove 2 E b q`, with the group-algebra action transported from the
Galois action on signed divisors.  The principal submodule consists exactly of
ideals of the original `New.BrumerStark.smoothUnits`.  No stability or
annihilation premise on an abstract replacement module is used.
-/

noncomputable section

open IsDedekindDomain NumberField New.BrumerStark
open New New.OddPart New.OddPart.RitterWeiss.Tate New.OddPart.SelmerLayer

namespace DKSW.LayerAction

open DKSW.IdealDivisorBridge DKSW.QuotientLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
attribute [local instance] layerBaseAlgebra ribetLayerCommGroup

variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))

private local instance : IsScalarTower (maximalRealSubfield E) E (layerField 2 E b) := by
  infer_instance

local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "GAL" => RibetLayerGroup 2 E b
local notation "T" => layerPlacesAbove 2 E b q
local notation "A" => MonoidAlgebra ℤ GAL
local notation "c" => layerConjugation 2 E b
local notation "cR" => MonoidAlgebra.of ℤ GAL c

/-- The checked literal stability of the smoothing set is the instance used by
all group-algebra scalar actions in this file. -/
local instance layerStablePrimes : StablePrimes GAL T :=
  stablePrimes_layerPlacesAbove b q

attribute [local instance] fractionalIdealGroupModule

/-- Full group-algebra stability of the range-principal ideals on the actual
fractional-ideal module. -/
theorem layer_group_smul_mem_principalIdealDivisors (r : A)
    {I : fractionalIdealsOff (R := 𝓞 H) (K := H) T}
    (hI : I ∈ principalIdealDivisors H T) :
    r • I ∈ principalIdealDivisors H T :=
  principalIdealDivisors_group_smul_mem T r hI

/-- A Galois generator acts on the ideal of a smooth unit by acting on that
unit.  Equality is proved through the canonical ideal/signed-divisor
equivalence, not by assigning a new action to principal ideals. -/
theorem layer_fractionalIdealDivAct_principalIdealOff (g : GAL)
    (z : New.BrumerStark.smoothUnits H T) :
    fractionalIdealDivAct T g (principalIdealOff H T z) =
      principalIdealOff H T (smoothAct T g z) := by
  apply (idealDivisorOffEquiv H T).injective
  change idealDivisorOff H T (fractionalIdealDivAct T g (principalIdealOff H T z)) =
    idealDivisorOff H T (principalIdealOff H T (smoothAct T g z))
  rw [idealDivisorOff_fractionalIdealDivAct,
    idealDivisorOff_principalIdealOff, idealDivisorOff_principalIdealOff]
  exact Subtype.ext (divMap_smoothAct T g z).symm

/-- Division of smooth units corresponds to subtraction of their principal
ideals in the additive model of the multiplicative ideal group. -/
theorem layer_principalIdealOff_div (x y : New.BrumerStark.smoothUnits H T) :
    principalIdealOff H T (x / y) = principalIdealOff H T x - principalIdealOff H T y := by
  apply (idealDivisorOffEquiv H T).injective
  rw [map_sub]
  change idealDivisorOff H T (principalIdealOff H T (x / y)) =
    idealDivisorOff H T (principalIdealOff H T x) -
      idealDivisorOff H T (principalIdealOff H T y)
  rw [idealDivisorOff_principalIdealOff,
    idealDivisorOff_principalIdealOff, idealDivisorOff_principalIdealOff]
  exact map_sub (divD H T) (Additive.ofMul x) (Additive.ofMul y)

/-- The integral `(1-c)` correction is literally the principal ideal of
`z / c(z)`, with `z / c(z)` still in the original smooth-unit subgroup. -/
theorem layer_one_sub_conj_smul_principalIdealOff (z : New.BrumerStark.smoothUnits H T) :
    (1 - cR) • principalIdealOff H T z =
      principalIdealOff H T (z / smoothAct T c z) := by
  rw [sub_smul, one_smul, of_smul_fractionalIdeal,
    layer_fractionalIdealDivAct_principalIdealOff, layer_principalIdealOff_div]

local instance layerCorrectionSMul :
    SMul (MinusRing cR)
      (MinusClass cR (principalSubmoduleOfGroupAction (G := GAL) T)) :=
  (correction_torsionSet
    (N := ClassModule (principalSubmoduleOfGroupAction (G := GAL) T)) cR).hasSMul

local instance layerCorrectionModule :
    Module (MinusRing cR)
      (MinusClass cR (principalSubmoduleOfGroupAction (G := GAL) T)) :=
  (correction_torsionSet
    (N := ClassModule (principalSubmoduleOfGroupAction (G := GAL) T)) cR).module

/-- Exact `(9) => (10)` on the real dyadic layer.  The remaining premise is
only the source annihilation in the two-stage minus class quotient.  Its
conclusion contains the original smooth-unit generator `z` and an ideal `a`
coprime to the literal smoothing set. -/
theorem layer_exists_smooth_principal_correction
    (δ : A) (P : fractionalIdealsOff (R := 𝓞 H) (K := H) T)
    (h9 : (Ideal.Quotient.mk (minusIdeal cR) δ) •
      (Submodule.Quotient.mk
        (Submodule.Quotient.mk P :
          ClassModule (principalSubmoduleOfGroupAction (G := GAL) T)) :
        MinusClass cR (principalSubmoduleOfGroupAction (G := GAL) T)) = 0) :
    ∃ z : New.BrumerStark.smoothUnits H T,
      ∃ a : fractionalIdealsOff (R := 𝓞 H) (K := H) T,
        δ • P = (principalIdealOff H T z :
          fractionalIdealsOff (R := 𝓞 H) (K := H) T) + (1 + cR) • a :=
  exists_smooth_principal_correction_of_minus_annihilation H T A
    (fun r _ hI => principalIdealDivisors_group_smul_mem T r hI) cR δ P h9

/-- The full integral `(9) => (10) => (11)` correction on the actual layer.
The final ideal is explicitly principal on `z / c(z)`, rather than on an
abstract element known only to belong to a stable submodule. -/
theorem layer_exists_smooth_anticonjugate_principal
    {δ ε : A} (hδε : (1 - cR) * δ = ε)
    (P : fractionalIdealsOff (R := 𝓞 H) (K := H) T)
    (h9 : (Ideal.Quotient.mk (minusIdeal cR) δ) •
      (Submodule.Quotient.mk
        (Submodule.Quotient.mk P :
          ClassModule (principalSubmoduleOfGroupAction (G := GAL) T)) :
        MinusClass cR (principalSubmoduleOfGroupAction (G := GAL) T)) = 0) :
    ∃ z : New.BrumerStark.smoothUnits H T,
      ∃ a : fractionalIdealsOff (R := 𝓞 H) (K := H) T,
        δ • P = (principalIdealOff H T z :
          fractionalIdealsOff (R := 𝓞 H) (K := H) T) + (1 + cR) • a ∧
        ε • P = principalIdealOff H T (z / smoothAct T c z) := by
  have hc : cR * cR = 1 := by
    rw [← map_mul, layerConj_sq, map_one]
  obtain ⟨w, hw, a, h10, h11, -⟩ :=
    p9_integral_of_minus_annihilation cR
      (principalSubmoduleOfGroupAction (G := GAL) T) hc hδε P h9
  change w ∈ principalIdealDivisors H T at hw
  obtain ⟨z, hz⟩ := (mem_principalIdealDivisors_iff H T).1 hw
  rw [← hz] at h10 h11
  exact ⟨z, a, h10, h11.trans (layer_one_sub_conj_smul_principalIdealOff b q z)⟩

end DKSW.LayerAction

#print axioms DKSW.LayerAction.layer_group_smul_mem_principalIdealDivisors
#print axioms DKSW.LayerAction.layer_fractionalIdealDivAct_principalIdealOff
#print axioms DKSW.LayerAction.layer_principalIdealOff_div
#print axioms DKSW.LayerAction.layer_one_sub_conj_smul_principalIdealOff
#print axioms DKSW.LayerAction.layer_exists_smooth_principal_correction
#print axioms DKSW.LayerAction.layer_exists_smooth_anticonjugate_principal
