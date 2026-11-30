import Mathlib

open Module
open WeierstrassCurve

namespace EllipticCurveRank.WeierstrassCurve

/-- Copied with the same fully qualified name and coefficients from pinned
FormalConjectures/Wikipedia/EllipticCurveRank.lean. -/
def elkies28 : Affine ℚ where
  a₁ := 1
  a₂ := -1
  a₃ := 1
  a₄ := -20067762415575526585033208209338542750930230312178956502
  a₆ := 34481611795030556467032985690390720374855944359319180361266008296291939448732243429

/-- Copied from the pinned discriminant test. -/
theorem Δ_elkies28 : elkies28.Δ =
    2 ^ 15 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3 *
    48463 * 20650099 * 315574902691581877528345013999136728634663121 *
    376018840263193489397987439236873583997122096511452343225772113000611087671413 := by
  rw [elkies28, Δ, b₂, b₄, b₆, b₈]; norm_num

instance elkies28IsElliptic : elkies28.IsElliptic where
  isUnit := by rw [Δ_elkies28]; norm_num

/-- The proposition in the pinned target, without using its sorry theorem as a term. -/
def targetType : Prop := finrank ℤ elkies28.Point = 28

#check targetType
#check (inferInstance : AddCommGroup elkies28.Point)
#check (inferInstance : Module ℤ elkies28.Point)
#print Module.finrank
#print axioms elkies28
#print axioms Δ_elkies28
#print axioms targetType

end EllipticCurveRank.WeierstrassCurve
