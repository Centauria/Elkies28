import K28SimpleTwoArithmetic

/-! All numerical inputs below are computed from the existing Lean witness
chunks. Ordinary `decide` checks the exponent, allowed slopes, and unit residue. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Elkies28.K28SimpleTwoArithmetic

open Elkies28.K28KummerWitnessData

lemma chi110_summary : summarize chi110_data = ⟨true, 17586, 1⟩ := by
  rw [chi110_data, summarize_flatten]
  decide

lemma chi101_summary : summarize chi101_data = ⟨true, 17516, 1⟩ := by
  rw [chi101_data, summarize_flatten]
  decide

#print axioms chi110_summary
#print axioms chi101_summary

end Elkies28.K28SimpleTwoArithmetic
