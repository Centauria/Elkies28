import TotalRealK28
import BKUnits
import Mathlib.NumberTheory.NumberField.DedekindZeta

open NumberField NumberField.InfinitePlace NumberField.Units

#check NumberField.dedekindZeta_residue
#check NumberField.dedekindZeta_residue_def
#check NumberField.dedekindZeta_residue_pos
#check K28TotallyReal.nrRealPlaces_eq_three
#check K28TotallyReal.nrComplexPlaces_eq_zero
#check Elkies28.BKUnits.torsionOrder_eq_two
#check NumberField.classNumber
#check Nat.card_eq_fintype_card
#check Additive
#check Nat.card_congr
#check NumberField.Units.regulator_pos

namespace Elkies28.K28AnalyticClassNumber

example : NumberField.torsionOrder K28Cubic.K = 2 := by
  exact Elkies28.BKUnits.torsionOrder_eq_two K28Cubic.finrank_K

example : (NumberField.dedekindZeta_residue K28Cubic.K) =
    (4 * NumberField.Units.regulator K28Cubic.K * NumberField.classNumber K28Cubic.K) /
      Real.sqrt |(NumberField.discr K28Cubic.K : ℝ)| := by
  rw [NumberField.dedekindZeta_residue_def, K28TotallyReal.nrRealPlaces_eq_three,
    K28TotallyReal.nrComplexPlaces_eq_zero,
    show NumberField.torsionOrder K28Cubic.K = 2 from
      Elkies28.BKUnits.torsionOrder_eq_two K28Cubic.finrank_K]
  norm_num
  ring

end Elkies28.K28AnalyticClassNumber
