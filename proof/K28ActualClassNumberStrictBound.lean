import K28AnalyticClassNumber
import K28Audit.AxiomCheck

/-! # Strict analytic consequences of the rational unit-box certificate

The two hypotheses below are exactly the mathematical outputs of the audited
unit-box and Dedekind-Euler bounds, *after* their geometric/Euler-factor
semantics are met. They are not an assumed class number and do not infer a
regulator value from a candidate unit. A strict upper bound is derived without
using `h ≤ floor(h)`. The resulting implication is an interface, not a completed
unit geometry or Euler-product proof. -/
namespace Elkies28.K28ActualClassNumberStrictBound

open NumberField
open K28AnalyticClassNumber

/-- Exact arithmetic form of a strict class-number bound when an external
rational residue upper bound and positive rational regulator lower bound are
provided. `S` bounds `sqrt(Dfield)` from below and `P` bounds four times the
residue from below. The explicit hypotheses ensure that no empty/infinite
`Nat.card` convention or floating point rounding is used. -/
theorem classNumber_lt_of_strict_residue_regulator {N : ℕ}
    {U P T : ℝ} (hU : 0 < U) (hP : 0 < P) (hT : 0 < T)
    (hud : Real.sqrt (K28Cubic.Dfield : ℝ) < U)
    (hR : T < NumberField.Units.regulator K28Cubic.K)
    (hres : NumberField.dedekindZeta_residue K28Cubic.K < P / 4)
    (hN : P * U < 16 * (N : ℝ) * T) :
    NumberField.classNumber K28Cubic.K < N := by
  have hRpos : 0 < NumberField.Units.regulator K28Cubic.K :=
    NumberField.Units.regulator_pos K28Cubic.K
  have hNpos : 0 < (N : ℝ) := by nlinarith
  rw [classNumber_lt_iff_analytic]
  have hp : NumberField.dedekindZeta_residue K28Cubic.K *
      Real.sqrt (K28Cubic.Dfield : ℝ) < P * U / 4 := by
    calc
      _ < (P / 4) * U := mul_lt_mul hres (le_of_lt hud) sqrt_Dfield_pos (by positivity)
      _ = _ := by ring
  have hRT : P * U < 16 * N * NumberField.Units.regulator K28Cubic.K := by
    nlinarith [mul_lt_mul_of_pos_left hR (by positivity : 0 < (16 : ℝ) * N)]
  have hal : P * U / 4 < 4 * N * NumberField.Units.regulator K28Cubic.K := by
    linarith
  exact hp.trans hal

/-- Deterministic integer square root yields a strict positive upper bound for
the actual field discriminant. Its square inequality is independently checked
by `norm_num` after unfolding `K28Cubic.Dfield`; no line wrapping of the large
integer is interpreted as syntax or as a string. -/
theorem discriminant_sqrt_upper :
    Real.sqrt (K28Cubic.Dfield : ℝ) <
      (553947366885912261002345277472518710886888834902740408569728066117621 : ℝ) := by
  rw [show (553947366885912261002345277472518710886888834902740408569728066117621 : ℝ) =
    Real.sqrt ((553947366885912261002345277472518710886888834902740408569728066117621 : ℝ)^2) by
    rw [Real.sqrt_sq (by positivity)]]
  apply Real.sqrt_lt_sqrt (by norm_num [K28Cubic.Dfield] : (0 : ℝ) ≤ (K28Cubic.Dfield : ℝ))
  norm_num [K28Cubic.Dfield]

#print sig classNumber_lt_of_strict_residue_regulator
#print sig discriminant_sqrt_upper
#print axioms classNumber_lt_of_strict_residue_regulator
#print axioms discriminant_sqrt_upper
assert_axioms_only classNumber_lt_of_strict_residue_regulator discriminant_sqrt_upper

end Elkies28.K28ActualClassNumberStrictBound
