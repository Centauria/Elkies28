import LayerPullbackComparison

/-!
# Old m5's complete orbit sum with the literal general-`F` character

This file only changes the presentation of the character on the unit side:
it is the actual character of `RibetLayerQuotient` whose pullback was
identified in `LayerPullbackComparison`.  The right-hand side remains old
m5's rational normalized reading.  In particular, the outer factor `2`, the
Jacobi parameter, the inverse `q`-value, and every rational depletion factor
are retained.  No rational-to-general-`F` Artin base-change equality is claimed.
-/

noncomputable section

namespace DKSW.GeneralFComparison

open New New.OddPart NumberField
open New.OddPart.SelmerLayer New.BrumerStark
open scoped Pointwise BigOperators

private local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩

variable {p c q : ℕ} [hp : Fact p.Prime] [NeZero q]
  {B : ClosurePlace} {J : QZ → DiscreteUnits Ω}
  (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω] (b : ℕ)

private local instance : NeZero (2 ^ b) := ⟨pow_ne_zero b (by decide)⟩

local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "Q" => RibetLayerQuotient 2 E b

local instance : Finite Q :=
  (layerPlusSubgroup 2 E b).toSubgroup.quotient_finite_of_isOpen
    (layerPlusSubgroup 2 E b).isOpen'
local instance : Fintype Q := Fintype.ofFinite _

/-- The complete inverse-orbit sum for the literal quotient character.  This is
old m5's theorem after the checked character conversion, with no alteration of
its constructive unit or of the constants on the right. -/
theorem sum_layerCharacter_orbit_eq_two_mul_normalized_cyclotomic_reading
    (hJ : IsJacobiFamily p B c (q * 2 ^ b) J)
    (hB : B.valuation (p : Ω) < 1) (hcq : c.Coprime q)
    (hcyc : Function.Surjective (cyclotomicCharMod (Γ := Gal(Ω / E)) Ω (2 ^ b)))
    (y : ZMod (2 ^ b)) (hy : y = 1) (P : FinPlace H) (hBP : IsPlaceOver B P)
    (hram : P.asIdeal.ramificationIdx (𝓞 ℚ) = 1)
    (hinertia : P.asIdeal.inertiaDeg (𝓞 ℚ) = 1)
    (ψ : (ZMod (2 ^ b))ˣ →* Multiplicative QZ)
    (hψ : ψ ≠ 1) (hodd : (cyclotomicDirichletCharacter ψ).Odd)
    (hqprime : q.Prime) (hqM : q.Coprime (2 ^ b)) (hcM : c.Coprime (2 ^ b)) :
    (∑ g : Q, qzToComplex (layerCyclotomicQuotientCharacter 2 E b ψ g) *
      (-(((layerQuotientRestriction 2 E b g⁻¹ • P).valuation H
        (New.OddPart.smoothedJacobiLayerUnit E b hJ
          (nsmul_ofZMod_self (2 ^ b) y) : H)).log : ℤ) : ℂ)) =
      2 * (2 * (cyclotomicDirichletCharacter ψ (q : ZMod (2 ^ b)))⁻¹ *
        ((c : ℂ) - (cyclotomicDirichletCharacter ψ (c : ZMod (2 ^ b)))⁻¹) *
      ((1 - QZChar.artinHeckeChar (cyclotomicQZChar ψ) (ratPlace hqprime).asIdeal *
          (q : ℂ)) *
        (∏ v ∈ (modulusPlaces_finite (M := 2 ^ b)).toFinset,
          (1 - QZChar.artinHeckeChar (cyclotomicQZChar ψ) v.asIdeal)) *
        QZChar.artinHeckeL (cyclotomicQZChar ψ) 0)) := by
  rw [show (∑ g : Q, qzToComplex (layerCyclotomicQuotientCharacter 2 E b ψ g) *
      (-(((layerQuotientRestriction 2 E b g⁻¹ • P).valuation H
        (New.OddPart.smoothedJacobiLayerUnit E b hJ
          (nsmul_ofZMod_self (2 ^ b) y) : H)).log : ℤ) : ℂ)) =
      ∑ g : Q, cyclotomicDirichletCharacter ψ
        (((layerPlusEmb 2 E b g).1 : (ZMod (2 ^ b))ˣ) : ZMod (2 ^ b)) *
      (-(((layerQuotientRestriction 2 E b g⁻¹ • P).valuation H
        (New.OddPart.smoothedJacobiLayerUnit E b hJ
          (nsmul_ofZMod_self (2 ^ b) y) : H)).log : ℤ) : ℂ) by
    apply Finset.sum_congr rfl
    intro g _
    rw [qzToComplex_layerCyclotomicQuotientCharacter]]
  exact DKSW.SmoothedLayer.sum_orbit_eq_two_mul_normalized_cyclotomic_reading
    E b hJ hB hcq hcyc y hy P hBP hram hinertia ψ hψ hodd hqprime hqM hcM

end DKSW.GeneralFComparison

#print axioms DKSW.GeneralFComparison.sum_layerCharacter_orbit_eq_two_mul_normalized_cyclotomic_reading
