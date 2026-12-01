import New.Congruences.FirstOrder.RibetLayerMinus

/-!
# Passing from the refined DKSW unit to the unscaled Brumer--Stark unit

Equation (11) of Dasgupta--Kakde--Silliman--Wang has divisor
`P^(Θ / 2^(n-2))`.  The statement used in `DKSWDyadicUnits` instead has the
unscaled `L_{S,T}` reading.  For `n ≥ 2`, the latter unit is the
`2^(n-2)`-power of the former.  This file proves the power arithmetic on
actual finite-place valuations, complex embeddings, character sums, and
smooth-unit congruences.  It does not assume or construct the refined unit.
-/

noncomputable section

open IsDedekindDomain NumberField WithZero New New.BrumerStark
open scoped Classical

namespace DKSW.Endpoint

section PowerArithmetic

variable {G H : Type*} [Group G] [Fintype G] [Field H] [NumberField H]
  {T : Set (FinPlace H)}

/-- Powers preserve the off-support valuation-one property. -/
theorem valuation_pow_eq_one (N : ℕ) (u : Hˣ) {S : Set (FinPlace H)}
    (hu : ∀ w ∉ S, w.valuation H (u : H) = 1) :
    ∀ w ∉ S, w.valuation H ((u ^ N : Hˣ) : H) = 1 := by
  intro w hw
  rw [Units.val_pow_eq_pow_val, map_pow, hu w hw, one_pow]

/-- Powers preserve absolute value one under every complex embedding. -/
theorem norm_pow_eq_one (N : ℕ) (u : Hˣ)
    (hu : ∀ φ : H →+* ℂ, ‖φ (u : H)‖ = 1) :
    ∀ φ : H →+* ℂ, ‖φ ((u ^ N : Hˣ) : H)‖ = 1 := by
  intro φ
  rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, hu φ, one_pow]

/-- A power of a smooth unit has the same valued congruence at every modulus
prime.  This is just closure of the actual `smoothUnits` subgroup, rather
than a separate binomial-congruence argument. -/
theorem valuation_pow_sub_one_lt_one (N : ℕ) (u : New.BrumerStark.smoothUnits H T) :
    ∀ w ∈ T, w.valuation H (((u : Hˣ) ^ N : H) - 1) < 1 := by
  intro w hw
  have hmem := (New.BrumerStark.smoothUnits H T).pow_mem u.property N
  exact hmem w hw

/-- The additive order of a power is the expected integer multiple. -/
theorem neg_log_valuation_pow (N : ℕ) (u : Hˣ) (w : FinPlace H) :
    -((w.valuation H ((u ^ N : Hˣ) : H)).log) =
      (N : ℤ) * (-((w.valuation H (u : H)).log)) := by
  rw [Units.val_pow_eq_pow_val, map_pow, WithZero.log_pow]
  simp only [nsmul_eq_mul, neg_mul_eq_neg_mul]
  ring

/-- If `u` has the refined character reading `N⁻¹ L`, then `u^N` has reading
`L`.  Both sides use the same finite-place orbit and no reindexing. -/
theorem character_sum_pow (N : ℕ) (hN : N ≠ 0) (v : G → FinPlace H)
    (L : (G →* ℂˣ) → ℂ) (u : Hˣ)
    (hu : ∀ χ : G →* ℂˣ,
      (∑ g : G, (χ g : ℂ) *
        (((-((v g).valuation H (u : H)).log : ℤ) : ℂ))) = (N : ℂ)⁻¹ * L χ) :
    ∀ χ : G →* ℂˣ,
      (∑ g : G, (χ g : ℂ) *
        (((-((v g).valuation H ((u ^ N : Hˣ) : H)).log : ℤ) : ℂ))) = L χ := by
  intro χ
  have hNℂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  calc
    (∑ g : G, (χ g : ℂ) *
      (((-((v g).valuation H ((u ^ N : Hˣ) : H)).log : ℤ) : ℂ))) =
        ∑ g : G, (χ g : ℂ) *
          (((N : ℤ) * (-((v g).valuation H (u : H)).log) : ℤ) : ℂ) := by
            apply Finset.sum_congr rfl
            intro g _
            rw [neg_log_valuation_pow]
    _ = (N : ℂ) * (∑ g : G, (χ g : ℂ) *
        (((-((v g).valuation H (u : H)).log : ℤ) : ℂ))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro g _
          push_cast
          ring
    _ = (N : ℂ) * ((N : ℂ)⁻¹ * L χ) := by rw [hu χ]
    _ = L χ := by field_simp

/-- Package all four conclusions for the power of a refined unit. -/
theorem exists_pow_unit_of_refined (N : ℕ) (hN : N ≠ 0) (v : G → FinPlace H)
    (S : Set (FinPlace H)) (L : (G →* ℂˣ) → ℂ)
    (u : New.BrumerStark.smoothUnits H T)
    (hoff : ∀ w ∉ S, w.valuation H ((u : Hˣ) : H) = 1)
    (hnorm : ∀ φ : H →+* ℂ, ‖φ ((u : Hˣ) : H)‖ = 1)
    (hread : ∀ χ : G →* ℂˣ,
      (∑ g : G, (χ g : ℂ) *
        (((-((v g).valuation H ((u : Hˣ) : H)).log : ℤ) : ℂ))) = (N : ℂ)⁻¹ * L χ) :
    ∃ x : Hˣ,
      (∀ w ∉ S, w.valuation H (x : H) = 1) ∧
      (∀ φ : H →+* ℂ, ‖φ (x : H)‖ = 1) ∧
      (∀ χ : G →* ℂˣ,
        (∑ g : G, (χ g : ℂ) *
          (((-((v g).valuation H (x : H)).log : ℤ) : ℂ))) = L χ) ∧
      (∀ w ∈ T, w.valuation H ((x : H) - 1) < 1) := by
  refine ⟨(u : Hˣ) ^ N, valuation_pow_eq_one N (u : Hˣ) hoff,
    norm_pow_eq_one N (u : Hˣ) hnorm,
    character_sum_pow N hN v L (u : Hˣ) hread, ?_⟩
  exact valuation_pow_sub_one_lt_one N u

end PowerArithmetic

section ActualDyadicLayer

open New.OddPart New.OddPart.SelmerLayer New.OddPart.RitterWeiss.Tate

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
attribute [local instance] layerBaseAlgebra ribetLayerCommGroup

variable (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "GAL" => RibetLayerGroup 2 E b

local instance : IsGalois F H := isGalois_layer_over_real (ℓ := 2) (E := E) b

/-- On an actual dyadic layer, the `2^(n-2)`-power of a refined unit has the
unscaled reading on the inverse translate of the selected prime.  The
hypothesis `hn` is the same `n ≥ 2` guard as in the proof of DKSW Theorem
1.1; the separate `n = 1` classical case is not claimed here. -/
theorem exists_layer_pow_unit_of_refined
    (hn : 2 ≤ Module.finrank ℚ F) (q : FinPlace F) (P : FinPlace H)
    (L : (GAL →* ℂˣ) → ℂ)
    (u : New.BrumerStark.smoothUnits H (layerPlacesAbove 2 E b q))
    (hoff : ∀ w : FinPlace H, w.below F ≠ P.below F →
      w.valuation H ((u : Hˣ) : H) = 1)
    (hnorm : ∀ φ : H →+* ℂ, ‖φ ((u : Hˣ) : H)‖ = 1)
    (hread : ∀ χ : GAL →* ℂˣ,
      (∑ g : GAL, (χ g : ℂ) *
        (-(((g⁻¹ • P : FinPlace H).valuation H ((u : Hˣ) : H)).log : ℤ) : ℂ)) =
        ((2 ^ (Module.finrank ℚ F - 2) : ℕ) : ℂ)⁻¹ * L χ) :
    ∃ x : Hˣ,
      (∀ w : FinPlace H, w.below F ≠ P.below F → w.valuation H (x : H) = 1) ∧
      (∀ φ : H →+* ℂ, ‖φ (x : H)‖ = 1) ∧
      (∀ χ : GAL →* ℂˣ,
        (∑ g : GAL, (χ g : ℂ) *
          (-(((g⁻¹ • P : FinPlace H).valuation H (x : H)).log : ℤ) : ℂ)) = L χ) ∧
      (∀ w ∈ layerPlacesAbove 2 E b q, w.valuation H ((x : H) - 1) < 1) := by
  let N : ℕ := 2 ^ (Module.finrank ℚ F - 2)
  have hN : N ≠ 0 := pow_ne_zero _ (by decide)
  exact exists_pow_unit_of_refined N hN (fun g : GAL ↦ g⁻¹ • P)
    {w : FinPlace H | w.below F = P.below F} L u hoff hnorm hread

end ActualDyadicLayer

end DKSW.Endpoint

#print axioms DKSW.Endpoint.valuation_pow_eq_one
#print axioms DKSW.Endpoint.norm_pow_eq_one
#print axioms DKSW.Endpoint.valuation_pow_sub_one_lt_one
#print axioms DKSW.Endpoint.neg_log_valuation_pow
#print axioms DKSW.Endpoint.character_sum_pow
#print axioms DKSW.Endpoint.exists_pow_unit_of_refined
#print axioms DKSW.Endpoint.exists_layer_pow_unit_of_refined
