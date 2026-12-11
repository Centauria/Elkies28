import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_10_8 : directPieceWith K28FastLiteral.rowCode weights 10 8017 9090 r10_8 (0, 759166) 704 := by decide +kernel
theorem direct_check_10_9 : directPieceWith K28FastLiteral.rowCode weights 10 9090 10176 r10_9 (0, 785329) 704 := by decide +kernel
theorem direct_check_10_10 : directPieceWith K28FastLiteral.rowCode weights 10 10176 11261 r10_10 (0, 804802) 704 := by decide +kernel
theorem direct_check_10_11 : directPieceWith K28FastLiteral.rowCode weights 10 11261 12334 r10_11 (0, 315441) 704 := by decide +kernel
theorem direct_check_10_12 : directPieceWith K28FastLiteral.rowCode weights 10 12334 13399 r10_12 (0, 727758) 704 := by decide +kernel
theorem direct_check_10_13 : directPieceWith K28FastLiteral.rowCode weights 10 13399 14464 r10_13 (0, 473838) 704 := by decide +kernel
theorem direct_check_10_14 : directPieceWith K28FastLiteral.rowCode weights 10 14464 15574 r10_14 (0, 470715) 704 := by decide +kernel
theorem direct_check_10_15 : directPieceWith K28FastLiteral.rowCode weights 10 15574 16698 r10_15 (0, 596743) 704 := by decide +kernel
end Elkies28.K28FourData
