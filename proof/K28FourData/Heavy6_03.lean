import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_6_24 : directPieceWith K28FastLiteral.rowCode weights 6 26039 27228 r6_24 (726276, 653465) 704 := by decide +kernel
theorem direct_check_6_25 : directPieceWith K28FastLiteral.rowCode weights 6 27228 28458 r6_25 (980458, 547204) 704 := by decide +kernel
theorem direct_check_6_26 : directPieceWith K28FastLiteral.rowCode weights 6 28458 29637 r6_26 (633476, 587725) 704 := by decide +kernel
theorem direct_check_6_27 : directPieceWith K28FastLiteral.rowCode weights 6 29637 30894 r6_27 (19412, 578164) 704 := by decide +kernel
theorem direct_check_6_28 : directPieceWith K28FastLiteral.rowCode weights 6 30894 32174 r6_28 (338895, 962001) 704 := by decide +kernel
theorem direct_check_6_29 : directPieceWith K28FastLiteral.rowCode weights 6 32174 33471 r6_29 (530791, 131119) 704 := by decide +kernel
theorem direct_check_6_30 : directPieceWith K28FastLiteral.rowCode weights 6 33471 34707 r6_30 (205528, 792454) 704 := by decide +kernel
theorem direct_check_6_31 : directPieceWith K28FastLiteral.rowCode weights 6 34707 35993 r6_31 (315616, 813570) 704 := by decide +kernel
end Elkies28.K28FourData
