import RouteE.CayleyHalfPlane
import RouteE.PhragmenLindelofExponentialGap
import K28Audit.AxiomCheck

/-!
# Phragmen–Lindelöf bound for the exact Route E numerator

This module only joins the two independently checked analytic-input-free
bounds. Holomorphicity and the weighted real-axis bound remain explicit inputs.
-/

open Bornology Filter

namespace Elkies28.RouteE

theorem exp_mul_norm_qCayley_le
    (B X Y : ℂ → ℂ) {a b ell : ℝ} (ha : 0 < a)
    (hQdiff : DiffContOnCl ℂ (fun s => qCayley a (B s) (X s) (Y s)) {s : ℂ | b < s.re})
    (hB : ∀ s : ℂ, b ≤ s.re → ‖B s‖ ≤ 1)
    (hX : ∀ s : ℂ, b ≤ s.re → 0 ≤ (X s).re)
    (hY : ∀ s : ℂ, b ≤ s.re → 0 ≤ (Y s).re)
    (hreal : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ =>
      ‖Complex.exp ((x : ℂ) * (ell : ℂ)) *
        qCayley a (B ((b : ℂ) + (x : ℂ))) (X ((b : ℂ) + (x : ℂ)))
          (Y ((b : ℂ) + (x : ℂ)))‖))
    {z : ℂ} (hz : 0 ≤ z.re) :
    Real.exp (z.re * ell) * ‖qCayley a (B ((b : ℂ) + z)) (X ((b : ℂ) + z))
      (Y ((b : ℂ) + z))‖ ≤ 1 / a + 2 / a ^ 2 := by
  exact exp_mul_norm_le_of_right_half_plane
    (fun s => qCayley a (B s) (X s) (Y s)) b ell (1 / a + 2 / a ^ 2)
    hQdiff (fun s hs => norm_qCayley_le ha (hB s hs) (hX s hs) (hY s hs)) hreal hz

assert_axioms_only exp_mul_norm_qCayley_le

end Elkies28.RouteE
