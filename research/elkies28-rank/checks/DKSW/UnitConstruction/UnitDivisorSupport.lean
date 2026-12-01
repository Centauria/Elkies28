import UnitFromPrincipalCorrection
import BasePrimeStability

/-!
# Divisor support and character readings for the DKSW unit

The support argument is an induction on the actual integral group algebra. It
does not assume that the resulting unit has the desired off-orbit valuations.
-/

noncomputable section

open IsDedekindDomain NumberField WithZero
open scoped nonZeroDivisors MonoidAlgebra

namespace DKSW.IdealDivisorBridge
open New New.BrumerStark

section CharacterReading

variable {H : Type*} [Field H] [NumberField H]
  {G : Type*} [CommGroup G] [MulSemiringAction G H]
  (T : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G T]
attribute [local instance] fractionalIdealGroupModule

/-- The pointwise valuation reading from an ideal equation (11) sums to the
literal character combination, with no prime-factorization restatement. -/
theorem sum_character_mul_neg_log_valuation_eq_idealDivisor
    {Q : Type*} [Fintype Q] (χ : Q → ℂ) (v : Q → HeightOneSpectrum (𝓞 H))
    (u : New.BrumerStark.smoothUnits H T) (ε : MonoidAlgebra ℤ G)
    (x : fractionalIdealsOff (R := 𝓞 H) (K := H) T)
    (hread : ∀ w : HeightOneSpectrum (𝓞 H),
      -(w.valuation H (((u : Hˣ) : H))).log = (idealDivisorOff H T (ε • x)).1 w) :
    (∑ g, χ g * (((-((v g).valuation H (((u : Hˣ) : H))).log : ℤ)) : ℂ)) =
      ∑ g, χ g * (((idealDivisorOff H T (ε • x)).1 (v g) : ℤ) : ℂ) := by
  apply Finset.sum_congr rfl
  intro g _
  rw [hread]

end CharacterReading

section Support

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
  {G : Type*} [CommGroup G] [MulSemiringAction G H]
  (T : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G T]
attribute [local instance] fractionalIdealGroupModule

/-- A generator translate of a divisor vanishes at `w` whenever the original
divisor vanishes at the inverse-translated place. -/
theorem idealDivisorOff_of_smul_eq_zero (g : G)
    (x : fractionalIdealsOff (R := 𝓞 H) (K := H) T)
    (w : HeightOneSpectrum (𝓞 H))
    (hw : (idealDivisorOff H T x).1 (primeAct g⁻¹ w) = 0) :
    (idealDivisorOff H T (MonoidAlgebra.of ℤ G g • x)).1 w = 0 := by
  rw [of_smul_fractionalIdeal, idealDivisorOff_fractionalIdealDivAct]
  change divAct g (idealDivisorOff H T x).1 w = 0
  rw [← primeAct_apply_inv g w, divAct_apply]
  exact hw

/-- Finite-support induction: a group-ring sum preserves a common zero of all
of its generator translates. -/
theorem idealDivisorOff_group_smul_eq_zero
    (x : fractionalIdealsOff (R := 𝓞 H) (K := H) T)
    (w : HeightOneSpectrum (𝓞 H)) (r : MonoidAlgebra ℤ G)
    (hg : ∀ g : G, (idealDivisorOff H T (MonoidAlgebra.of ℤ G g • x)).1 w = 0) :
    (idealDivisorOff H T (r • x)).1 w = 0 := by
  induction r using MonoidAlgebra.induction_on with
  | of g => exact hg g
  | add r s hr hs =>
      rw [add_smul, map_add]
      simpa using congrArg₂ (· + ·) hr hs
  | smul z r hr =>
      rw [Algebra.smul_def, mul_smul]
      change (idealDivisorOff H T
        ((fractionalIdealRepresentation (H := H) T (G := G)).asAlgebraHom
          (algebraMap ℤ (MonoidAlgebra ℤ G) z) (r • x))).1 w = 0
      rw [(fractionalIdealRepresentation (H := H) T (G := G)).asAlgebraHom.commutes]
      simpa [Algebra.smul_def] using congrArg (fun n : ℤ => z * n) hr

/-- If the divisor of `x` is supported above `p` and the group action preserves
base places, every group-ring translate has the same support restriction. -/
theorem idealDivisorOff_group_smul_eq_zero_of_below_ne
    (p : FinPlace F)
    (hbase : ∀ (g : G) (w : FinPlace H),
      FinPlace.below F (primeAct g w) = w.below F)
    (x : fractionalIdealsOff (R := 𝓞 H) (K := H) T)
    (hx : ∀ w : FinPlace H, w.below F ≠ p →
      (idealDivisorOff H T x).1 w = 0)
    (w : FinPlace H) (hw : w.below F ≠ p) (r : MonoidAlgebra ℤ G) :
    (idealDivisorOff H T (r • x)).1 w = 0 := by
  apply idealDivisorOff_group_smul_eq_zero T x w r
  intro g
  apply idealDivisorOff_of_smul_eq_zero T g x w
  apply hx
  rw [hbase]
  exact hw

end Support

/-- For an actual algebra automorphism, the two `primeAct` presentations agree
on the prime below; this is the existing ring-automorphism base calculation. -/
theorem below_primeAct_algEquiv {F H : Type*} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H]
    (σ : H ≃ₐ[F] H) (w : FinPlace H) :
    FinPlace.below F (primeAct (G := H ≃ₐ[F] H) σ w) = w.below F := by
  change (primeAct (G := RingAut H) σ.toRingEquiv w).under (𝓞 F) = w.under (𝓞 F)
  exact DKSW.under_primeAct_algEquiv σ w

section DyadicSupport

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


/-- The nested definition of `layerPlacesAbove` is the direct real-base prime
used in the literal DKSW endpoint. -/
theorem mem_layerPlacesAbove_iff_below (w : FinPlace H) :
    w ∈ layerPlacesAbove 2 E b q ↔ w.below F = q := by
  change (w.below E).below F = q ↔ w.below F = q
  have h : (w.below E).below F = w.below F := by
    apply HeightOneSpectrum.ext
    ext x
    rfl
  rw [h]

/-- Literal endpoint form of the `T`-congruence. -/
theorem layer_unit_valuation_sub_one_lt_one_of_below_eq
    (u : New.BrumerStark.smoothUnits H T) (w : FinPlace H) (hw : w.below F = q) :
    w.valuation H ((((u : Hˣ) : H)) - 1) < 1 :=
  u.property w ((mem_layerPlacesAbove_iff_below b q w).2 hw)

/-- Literal off-base support for every group-ring translate on the dyadic
layer. -/
theorem layer_idealDivisorOff_group_smul_eq_zero_of_below_ne
    (p : FinPlace F) (x : fractionalIdealsOff (R := 𝓞 H) (K := H) T)
    (hx : ∀ w : FinPlace H, w.below F ≠ p → (idealDivisorOff H T x).1 w = 0)
    (w : FinPlace H) (hw : w.below F ≠ p) (r : MonoidAlgebra ℤ GAL) :
    (idealDivisorOff H T (r • x)).1 w = 0 :=
  idealDivisorOff_group_smul_eq_zero_of_below_ne T p
    (fun g v => below_primeAct_algEquiv g v) x hx w hw r

/-- Hence the unit obtained from (10) has the literal off-`p` valuation
conclusion whenever the original ideal is supported above `p`. -/
theorem layer_unit_valuation_eq_one_of_below_ne
    (p : FinPlace F) (u : New.BrumerStark.smoothUnits H T)
    (ε : MonoidAlgebra ℤ GAL) (x : fractionalIdealsOff (R := 𝓞 H) (K := H) T)
    (hread : ∀ w : FinPlace H,
      -(w.valuation H (((u : Hˣ) : H))).log = (idealDivisorOff H T (ε • x)).1 w)
    (hx : ∀ w : FinPlace H, w.below F ≠ p → (idealDivisorOff H T x).1 w = 0)
    (w : FinPlace H) (hw : w.below F ≠ p) :
    w.valuation H (((u : Hˣ) : H)) = 1 :=
  valuation_eq_one_of_principalCorrection_of_divisor_eq_zero T hread w
    (layer_idealDivisorOff_group_smul_eq_zero_of_below_ne b q p x hx w hw ε)

end DyadicSupport

#print axioms sum_character_mul_neg_log_valuation_eq_idealDivisor
#print axioms idealDivisorOff_of_smul_eq_zero
#print axioms idealDivisorOff_group_smul_eq_zero
#print axioms idealDivisorOff_group_smul_eq_zero_of_below_ne
#print axioms below_primeAct_algEquiv
#print axioms mem_layerPlacesAbove_iff_below
#print axioms layer_unit_valuation_sub_one_lt_one_of_below_eq
#print axioms layer_idealDivisorOff_group_smul_eq_zero_of_below_ne
#print axioms layer_unit_valuation_eq_one_of_below_ne

end DKSW.IdealDivisorBridge
