import K28SelectedRowLiteralData
import K28Audit.AxiomCheck

namespace Elkies28.K28SelectedRowLiteralData

/-- Compile-time endpoint checks against the actual imported source constants. -/
example : selectedRow 0 = 0 := by decide +kernel
example : selectedRow 92637 = 149154 := by decide +kernel
example : selectedRow 92638 = 0 := by decide +kernel
example : ¬ (0 + 1 = 0) := by decide +kernel
example : ¬ (92637 + 1 < 92638) := by decide +kernel
example : ¬ (149154 < 149154 ∨ 149155 < 149155) := by decide +kernel

/-- Definitions cannot be replaced by a default out-of-range index. -/
example : (selectedLiteral 0 : Nat) = 0 := by decide +kernel
example : (selectedLiteral 92637 : Nat) = 149154 := by decide +kernel
example : Function.Injective selectedLiteral := selectedLiteral_injective

end Elkies28.K28SelectedRowLiteralData
