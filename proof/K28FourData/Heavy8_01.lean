-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d8_8 : directPieceWith K28FastLiteral.rowCode weights 8 8017 9090 r8_8 (0, 759166) 704 := by decide +kernel
theorem d8_9 : directPieceWith K28FastLiteral.rowCode weights 8 9090 10176 r8_9 (0, 785329) 704 := by decide +kernel
theorem d8_10 : directPieceWith K28FastLiteral.rowCode weights 8 10176 11261 r8_10 (0, 804802) 704 := by decide +kernel
theorem d8_11 : directPieceWith K28FastLiteral.rowCode weights 8 11261 12334 r8_11 (0, 315441) 704 := by decide +kernel
theorem d8_12 : directPieceWith K28FastLiteral.rowCode weights 8 12334 13399 r8_12 (0, 727758) 704 := by decide +kernel
theorem d8_13 : directPieceWith K28FastLiteral.rowCode weights 8 13399 14464 r8_13 (0, 473838) 704 := by decide +kernel
theorem d8_14 : directPieceWith K28FastLiteral.rowCode weights 8 14464 15574 r8_14 (0, 470715) 704 := by decide +kernel
theorem d8_15 : directPieceWith K28FastLiteral.rowCode weights 8 15574 16698 r8_15 (0, 596743) 704 := by decide +kernel
end Elkies28.K28FourData
