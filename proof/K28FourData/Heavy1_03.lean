import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_1_24 : directPieceWith K28FastLiteral.rowCode weights 1 26039 27228 r1_24 (40410, 483393) 704 := by decide +kernel
theorem direct_check_1_25 : directPieceWith K28FastLiteral.rowCode weights 1 27228 28458 r1_25 (100467, 554345) 704 := by decide +kernel
theorem direct_check_1_26 : directPieceWith K28FastLiteral.rowCode weights 1 28458 29637 r1_26 (458789, 861190) 704 := by decide +kernel
theorem direct_check_1_27 : directPieceWith K28FastLiteral.rowCode weights 1 29637 30894 r1_27 (977598, 991002) 704 := by decide +kernel
theorem direct_check_1_28 : directPieceWith K28FastLiteral.rowCode weights 1 30894 32174 r1_28 (986876, 497208) 704 := by decide +kernel
theorem direct_check_1_29 : directPieceWith K28FastLiteral.rowCode weights 1 32174 33471 r1_29 (928017, 120911) 704 := by decide +kernel
theorem direct_check_1_30 : directPieceWith K28FastLiteral.rowCode weights 1 33471 34707 r1_30 (82589, 832277) 704 := by decide +kernel
theorem direct_check_1_31 : directPieceWith K28FastLiteral.rowCode weights 1 34707 35993 r1_31 (67029, 256092) 704 := by decide +kernel
end Elkies28.K28FourData
