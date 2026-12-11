-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d9_56 : directPieceWith K28FastLiteral.rowCode weights 9 69253 70790 r9_56 (955057, 679342) 704 := by decide +kernel
theorem d9_57 : directPieceWith K28FastLiteral.rowCode weights 9 70790 72258 r9_57 (1023053, 551237) 704 := by decide +kernel
theorem d9_58 : directPieceWith K28FastLiteral.rowCode weights 9 72258 73788 r9_58 (817566, 67027) 704 := by decide +kernel
theorem d9_59 : directPieceWith K28FastLiteral.rowCode weights 9 73788 75352 r9_59 (552184, 221555) 704 := by decide +kernel
theorem d9_60 : directPieceWith K28FastLiteral.rowCode weights 9 75352 76848 r9_60 (10913, 640263) 704 := by decide +kernel
theorem d9_61 : directPieceWith K28FastLiteral.rowCode weights 9 76848 78355 r9_61 (114454, 649185) 704 := by decide +kernel
theorem d9_62 : directPieceWith K28FastLiteral.rowCode weights 9 78355 79931 r9_62 (703065, 342787) 704 := by decide +kernel
theorem d9_63 : directPieceWith K28FastLiteral.rowCode weights 9 79931 81429 r9_63 (170663, 795252) 704 := by decide +kernel
end Elkies28.K28FourData
