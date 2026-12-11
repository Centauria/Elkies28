import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_12_8 : directPieceWith K28FastLiteral.rowCode weights 12 8017 9090 r12_8 (0, 759166) 704 := by decide +kernel
theorem direct_check_12_9 : directPieceWith K28FastLiteral.rowCode weights 12 9090 10176 r12_9 (0, 785329) 704 := by decide +kernel
theorem direct_check_12_10 : directPieceWith K28FastLiteral.rowCode weights 12 10176 11261 r12_10 (0, 804802) 704 := by decide +kernel
theorem direct_check_12_11 : directPieceWith K28FastLiteral.rowCode weights 12 11261 12334 r12_11 (0, 315441) 704 := by decide +kernel
theorem direct_check_12_12 : directPieceWith K28FastLiteral.rowCode weights 12 12334 13399 r12_12 (0, 727758) 704 := by decide +kernel
theorem direct_check_12_13 : directPieceWith K28FastLiteral.rowCode weights 12 13399 14464 r12_13 (0, 473838) 704 := by decide +kernel
theorem direct_check_12_14 : directPieceWith K28FastLiteral.rowCode weights 12 14464 15574 r12_14 (0, 470715) 704 := by decide +kernel
theorem direct_check_12_15 : directPieceWith K28FastLiteral.rowCode weights 12 15574 16698 r12_15 (0, 596743) 704 := by decide +kernel
end Elkies28.K28FourData
