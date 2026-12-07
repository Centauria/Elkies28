import Lib.ClassField.Global.QuadraticHeckeFamily

set_option maxHeartbeats 400000

/-! A completion-level form of Hensel's square-root criterion.  This version
also covers dyadic places and permits a non-integral normalized element. -/

open NumberField IsDedekindDomain WithZero
open scoped NumberField

namespace Elkies28.K28HenselSquareCompletion

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem isSquare_algebraMap_of_valuation_sub_sq_le
    (v : HeightOneSpectrum (𝓞 K)) (x r : K)
    (hr : Valued.v (algebraMap K (New.LocField v) r) = 1)
    (hx : Valued.v (algebraMap K (New.LocField v) x -
      algebraMap K (New.LocField v) r * algebraMap K (New.LocField v) r) ≤
      Valued.v (4 : New.LocField v) * WithZero.exp (-1 : ℤ)) :
    IsSquare (algebraMap K (New.LocField v) x) := by
  have hr0 : algebraMap K (New.LocField v) r ≠ 0 := by
    intro h
    have hzero : (0 : ℤᵐ⁰) = 1 := by simpa [h] using hr
    exact zero_ne_one hzero
  have heq : algebraMap K (New.LocField v) x /
      (algebraMap K (New.LocField v) r * algebraMap K (New.LocField v) r) - 1 =
      (algebraMap K (New.LocField v) x -
        algebraMap K (New.LocField v) r * algebraMap K (New.LocField v) r) /
      (algebraMap K (New.LocField v) r * algebraMap K (New.LocField v) r) := by
    field_simp
  have hval : Valued.v (algebraMap K (New.LocField v) x /
      (algebraMap K (New.LocField v) r * algebraMap K (New.LocField v) r) - 1) ≤
      Valued.v (4 : New.LocField v) * WithZero.exp (-1 : ℤ) := by
    rw [heq, Valuation.map_div, map_mul, hr]
    simpa using hx
  have hnorm := New.isSquare_of_v_sub_one_le (v := v) hval
  have hrsquare : IsSquare (algebraMap K (New.LocField v) r *
      algebraMap K (New.LocField v) r) := by
    exact ⟨algebraMap K (New.LocField v) r, rfl⟩
  have hprod := hnorm.mul hrsquare
  rw [div_mul_cancel₀ _ (mul_ne_zero hr0 hr0)] at hprod
  exact hprod

#print sig isSquare_algebraMap_of_valuation_sub_sq_le
#print axioms isSquare_algebraMap_of_valuation_sub_sq_le

end
end Elkies28.K28HenselSquareCompletion
