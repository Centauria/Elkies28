-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_13_56 : directPieceWith K28FastLiteral.rowCode weights 13 69253 70790 r13_56 (955057, 679342) 704 := by decide +kernel
theorem direct_check_13_57 : directPieceWith K28FastLiteral.rowCode weights 13 70790 72258 r13_57 (1023053, 551237) 704 := by decide +kernel
theorem direct_check_13_58 : directPieceWith K28FastLiteral.rowCode weights 13 72258 73788 r13_58 (817566, 67027) 704 := by decide +kernel
theorem direct_check_13_59 : directPieceWith K28FastLiteral.rowCode weights 13 73788 75352 r13_59 (552184, 221555) 704 := by decide +kernel
theorem direct_check_13_60 : directPieceWith K28FastLiteral.rowCode weights 13 75352 76848 r13_60 (10913, 640263) 704 := by decide +kernel
theorem direct_check_13_61 : directPieceWith K28FastLiteral.rowCode weights 13 76848 78355 r13_61 (114454, 649185) 704 := by decide +kernel
theorem direct_check_13_62 : directPieceWith K28FastLiteral.rowCode weights 13 78355 79931 r13_62 (703065, 342787) 704 := by decide +kernel
theorem direct_check_13_63 : directPieceWith K28FastLiteral.rowCode weights 13 79931 81429 r13_63 (170663, 795252) 704 := by decide +kernel
end Elkies28.K28FourData
