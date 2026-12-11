import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_1_48 : directPieceWith K28FastLiteral.rowCode weights 1 57473 58920 r1_48 (501821, 404164) 704 := by decide +kernel
theorem direct_check_1_49 : directPieceWith K28FastLiteral.rowCode weights 1 58920 60350 r1_49 (628921, 817892) 704 := by decide +kernel
theorem direct_check_1_50 : directPieceWith K28FastLiteral.rowCode weights 1 60350 61779 r1_50 (654957, 944021) 704 := by decide +kernel
theorem direct_check_1_51 : directPieceWith K28FastLiteral.rowCode weights 1 61779 63248 r1_51 (640206, 716371) 704 := by decide +kernel
theorem direct_check_1_52 : directPieceWith K28FastLiteral.rowCode weights 1 63248 64710 r1_52 (176330, 48422) 704 := by decide +kernel
theorem direct_check_1_53 : directPieceWith K28FastLiteral.rowCode weights 1 64710 66222 r1_53 (1010991, 645647) 704 := by decide +kernel
theorem direct_check_1_54 : directPieceWith K28FastLiteral.rowCode weights 1 66222 67690 r1_54 (247272, 148416) 704 := by decide +kernel
theorem direct_check_1_55 : directPieceWith K28FastLiteral.rowCode weights 1 67690 69253 r1_55 (935734, 547989) 704 := by decide +kernel
end Elkies28.K28FourData
