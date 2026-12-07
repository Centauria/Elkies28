import P7SolArithmetic

namespace Elkies28.SevenLocalSquares
open K28KummerWitnessData

set_option maxRecDepth 262144
set_option maxHeartbeats 6000000

/-- This computation runs in the Lean kernel against the actual input chunks. -/
theorem chi110_digits : chunksDigits chi110_chunks = ⟨2,0,2⟩ := by decide +kernel

theorem chi101_digits : chunksDigits chi101_chunks = ⟨1,1,0⟩ := by decide +kernel

#print axioms chi110_digits
#print axioms chi101_digits
end Elkies28.SevenLocalSquares
