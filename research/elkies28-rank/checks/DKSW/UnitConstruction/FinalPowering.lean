import New.Congruences.BrumerStark.SelmerModule

/-!
# The final power in DKSW's proof of Theorem 1.1

Equation (11) of arXiv:2310.16399v1 has exponent `Θ / 2^(n-2)`, whereas
Theorem 1.1(3) has the unscaled value.  Thus the unit produced from (11)
must still be raised to `2^(n-2)`.  This file checks that operation on the
real finite-place valuations and on the unchanged `smoothUnits` subgroup.
The input is a normalized unit and its scaled character readings, not the
desired unscaled unit.
-/

noncomputable section
open scoped Classical BigOperators
open IsDedekindDomain NumberField
open New New.BrumerStark

namespace DKSWAudit

/-- Raising a normalized smooth unit to the `N`-th power removes a factor
`N` from its scaled inverse-orbit character readings.  All three other
Brumer--Stark conclusions are preserved.  `B` is the exceptional set of
finite places (above the completely split base prime in the application). -/
theorem exists_pow_smoothUnit_of_scaled_readings
    {H : Type} [Field H] [NumberField H]
    {G : Type} [Group G] [Fintype G]
    (T B : Set (HeightOneSpectrum (𝓞 H))) (v : G → HeightOneSpectrum (𝓞 H))
    (a L : (G →* ℂˣ) → ℂ) (N : ℕ)
    (u : smoothUnits H T)
    (hoff : ∀ w : HeightOneSpectrum (𝓞 H), w ∉ B → w.valuation H ((u : Hˣ) : H) = 1)
    (harch : ∀ φ : H →+* ℂ, ‖φ ((u : Hˣ) : H)‖ = 1)
    (hread : ∀ χ : G →* ℂˣ,
      (∑ g : G, (χ g : ℂ) *
        (-(((v g).valuation H ((u : Hˣ) : H)).log : ℤ)) ) = a χ)
    (hscale : ∀ χ, (N : ℂ) * a χ = L χ) :
    ∃ u' : Hˣ,
      u' ∈ smoothUnits H T ∧
      (∀ w : HeightOneSpectrum (𝓞 H), w ∉ B → w.valuation H (u' : H) = 1) ∧
      (∀ φ : H →+* ℂ, ‖φ (u' : H)‖ = 1) ∧
      (∀ χ : G →* ℂˣ,
        (∑ g : G, (χ g : ℂ) *
          (-(((v g).valuation H (u' : H)).log : ℤ)) ) = L χ) := by
  have hlog (w : HeightOneSpectrum (𝓞 H)) :
      (-(((w.valuation H (((u : Hˣ) ^ N : Hˣ) : H)).log : ℤ) : ℂ)) =
        (N : ℂ) * (-(((w.valuation H ((u : Hˣ) : H)).log : ℤ) : ℂ)) := by
    simp [WithZero.log_pow]
  refine ⟨(u : Hˣ) ^ N, (smoothUnits H T).pow_mem u.property N, ?_, ?_, ?_⟩
  · intro w hw
    simp [hoff w hw]
  · intro φ
    simp [harch φ]
  · intro χ
    calc
      (∑ g : G, (χ g : ℂ) *
          (-(((v g).valuation H (((u : Hˣ) ^ N : Hˣ) : H)).log : ℤ))) =
          ∑ g : G, (χ g : ℂ) * ((N : ℂ) *
            (-(((v g).valuation H ((u : Hˣ) : H)).log : ℤ))) := by
              apply Finset.sum_congr rfl
              intro g _
              rw [hlog]
      _ = (N : ℂ) * (∑ g : G, (χ g : ℂ) *
            (-(((v g).valuation H ((u : Hˣ) : H)).log : ℤ))) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro g _
              ring
      _ = (N : ℂ) * a χ := by rw [hread]
      _ = L χ := hscale χ

#print axioms exists_pow_smoothUnit_of_scaled_readings

end DKSWAudit
