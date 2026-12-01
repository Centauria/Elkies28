/-
Exact polynomial comparison between the canonical `toCharNeTwoNF` normalization
of the pinned Elkies model and the concrete K28 cubic.

This is a component, not a field-isomorphism theorem and not an upper rank bound.
The alternate polynomial `q` is read off from the earlier GP model-script, but all
of the following new relations are rechecked by the Lean kernel here:

* `e28Normal.a₂ = -3/4`, `a₄ = original a₄ + 1/2`, `a₆ = original a₆ + 1/4`;
* `q(4X) = 64 * e28Normal.f`;
* `q(1 - 3T) = -27 * hQ(T)` pointwise in every field of characteristic zero;
* if `β` is an `hQ` root, then `1 - 3β` is a `q` root, including the actual
  `AdjoinRoot.root K28Cubic.hQ` in `K28Cubic.K`.

What remains open is an actual `AlgEquiv` to the normalized curve's root field,
total reality of K28, and all class-rank/Brumer–Kramer inputs. There is no `sorry`,
new axiom, `native_decide`, or use of the upstream `mordell_weil` placeholder.
-/

import NormalDescent
import K28Cubic

open Polynomial

namespace Elkies28.NormalFieldModels

noncomputable def e28Normal : WeierstrassCurve.Affine ℚ := ElkiesDescent.e28Normal

noncomputable def q : ℚ[X] :=
  X ^ 3 - C 3 * X ^ 2
    - C 321084198649208425360531331349416684014883684994863304024 * X
    + C 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472

theorem e28Normal_a₂ : ElkiesDescent.e28Normal.a₂ = (-3 / 4 : ℚ) := by
  norm_num [ElkiesDescent.e28Normal, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.toCharNeTwoNF, EllipticCurveRank.WeierstrassCurve.elkies28]

theorem e28Normal_a₄ : ElkiesDescent.e28Normal.a₄ =
    (-20067762415575526585033208209338542750930230312178956502 + 1 / 2 : ℚ) := by
  norm_num [ElkiesDescent.e28Normal, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.toCharNeTwoNF, EllipticCurveRank.WeierstrassCurve.elkies28]

theorem e28Normal_a₆ : ElkiesDescent.e28Normal.a₆ =
    (34481611795030556467032985690390720374855944359319180361266008296291939448732243429
      + 1 / 4 : ℚ) := by
  norm_num [ElkiesDescent.e28Normal, WeierstrassCurve.variableChange_a₆,
    WeierstrassCurve.toCharNeTwoNF, EllipticCurveRank.WeierstrassCurve.elkies28]

theorem q_at_four_mul : q.comp (C 4 * X) = C 64 * ElkiesDescent.e28Normal.f := by
  ext n
  rw [comp_C_mul_X_coeff]
  obtain (_ | _ | _ | _ | n) := n <;>
    norm_num [q, WeierstrassCurve.Affine.f, ElkiesDescent.e28Normal,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, WeierstrassCurve.toCharNeTwoNF,
      EllipticCurveRank.WeierstrassCurve.elkies28]
  case succ.succ.succ.succ =>
    split_ifs with h <;> norm_num [h]

/-- The exact algebraic relation from the KSW root to the scaled short-model root. -/
theorem q_eval_one_sub_three_mul {F : Type*} [Field F] [CharZero F] (t : F) :
    q.eval₂ (algebraMap ℚ F) (1 - 3 * t) =
      -27 * K28Cubic.hQ.eval₂ (algebraMap ℚ F) t := by
  norm_num [q, K28Cubic.hQ, K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  ring

theorem q_root_of_h_root {F : Type*} [Field F] [CharZero F] {t : F}
    (ht : K28Cubic.hQ.eval₂ (algebraMap ℚ F) t = 0) :
    q.eval₂ (algebraMap ℚ F) (1 - 3 * t) = 0 := by
  rw [q_eval_one_sub_three_mul, ht, mul_zero]

theorem q_root_at_K28_root :
    q.eval₂ (algebraMap ℚ K28Cubic.K) (1 - 3 * AdjoinRoot.root K28Cubic.hQ) = 0 :=
  q_root_of_h_root K28Cubic.eval₂_root_eq_zero

#print axioms Elkies28.NormalFieldModels.e28Normal_a₂
#print axioms Elkies28.NormalFieldModels.e28Normal_a₄
#print axioms Elkies28.NormalFieldModels.e28Normal_a₆
#print axioms Elkies28.NormalFieldModels.q_at_four_mul
#print axioms Elkies28.NormalFieldModels.q_eval_one_sub_three_mul
#print axioms Elkies28.NormalFieldModels.q_root_of_h_root
#print axioms Elkies28.NormalFieldModels.q_root_at_K28_root

end Elkies28.NormalFieldModels
