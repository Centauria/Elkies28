import SaturatedDyadicUnits

/-!
# Sharper automatic saturation on the physical cyclotomic tower

The modulus `q₀` is divisible by `18480 = 2^4 * 1155`, while
`towerDeg s` is divisible by `2^s`. Consequently every physical stage
`s` is saturated through depth `s + 4`, three dyadic depths beyond the
previously recorded `two_pow_dvd_q₁` bound. The literal DKSW unit theorem
therefore holds on all those layers, without a Fitting, annihilation, or
full-dual hypothesis. Depths above `s + 4` are not covered by this argument.
-/

noncomputable section
open New New.OddPart NumberField

namespace DKSW.PhysicalSaturation

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- The exact elementary divisibility supplied by `18480 ∣ q₀` and the
power of two in `towerDeg`. -/
theorem two_pow_stage_add_four_dvd_q₁ (P : Parameters k) (s : ℕ) :
    2 ^ (s + 4) ∣ P.q₁ s := by
  have hq₀ : 2 ^ 4 ∣ P.q₀ := by
    exact (by norm_num : 2 ^ 4 ∣ 18480).trans P.dvd_18480
  have htower : 2 ^ s ∣ 3 ^ (Nat.log 3 s + 5) * 2 ^ s :=
    dvd_mul_left _ _
  have hmul := mul_dvd_mul hq₀ htower
  rw [pow_add, mul_comm (2 ^ s) (2 ^ 4)]
  simpa only [Parameters.q₁, towerDeg] using hmul

/-- Every layer through depth `s + 4` is saturated. -/
theorem saturated_of_depth_le_stage_add_four
    (P : Parameters k) (s b : ℕ) (hb : b ≤ s + 4) :
    2 ^ b ∣ P.q₁ s :=
  (pow_dvd_pow 2 hb).trans (two_pow_stage_add_four_dvd_q₁ P s)

/-- The untouched literal DKSW dyadic-unit proposition holds on every
physical layer with `b ≤ s + 4`. -/
theorem dkswDyadicUnits_of_depth_le_stage_add_four
    (P : Parameters k) (s b : ℕ) (hb : b ≤ s + 4) :
    ERHLiteratureInputs.DKSWDyadicUnits (P.E s) b := by
  exact SplitSaturated.dkswDyadicUnits_of_saturated P s b
    (saturated_of_depth_le_stage_add_four P s b hb)

/-- Any genuinely nonsaturated physical layer lies strictly above the new
automatic range. This is only a scope statement, not a nonsplit proof. -/
theorem stage_add_four_lt_of_not_saturated
    (P : Parameters k) (s b : ℕ) (hd : ¬ 2 ^ b ∣ P.q₁ s) :
    s + 4 < b := by
  by_contra hb
  exact hd (saturated_of_depth_le_stage_add_four P s b (Nat.le_of_not_gt hb))

#print axioms DKSW.PhysicalSaturation.two_pow_stage_add_four_dvd_q₁
#print axioms DKSW.PhysicalSaturation.saturated_of_depth_le_stage_add_four
#print axioms DKSW.PhysicalSaturation.dkswDyadicUnits_of_depth_le_stage_add_four
#print axioms DKSW.PhysicalSaturation.stage_add_four_lt_of_not_saturated

end DKSW.PhysicalSaturation
