import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_10_24 : directPieceWith K28FastLiteral.rowCode weights 10 26039 27228 r10_24 (0, 1025291) 704 := by decide +kernel
theorem direct_check_10_25 : directPieceWith K28FastLiteral.rowCode weights 10 27228 28458 r10_25 (0, 16376) 704 := by decide +kernel
theorem direct_check_10_26 : directPieceWith K28FastLiteral.rowCode weights 10 28458 29637 r10_26 (0, 633705) 704 := by decide +kernel
theorem direct_check_10_27 : directPieceWith K28FastLiteral.rowCode weights 10 29637 30894 r10_27 (0, 40969) 704 := by decide +kernel
theorem direct_check_10_28 : directPieceWith K28FastLiteral.rowCode weights 10 30894 32174 r10_28 (0, 106761) 704 := by decide +kernel
theorem direct_check_10_29 : directPieceWith K28FastLiteral.rowCode weights 10 32174 33471 r10_29 (0, 637320) 704 := by decide +kernel
theorem direct_check_10_30 : directPieceWith K28FastLiteral.rowCode weights 10 33471 34707 r10_30 (0, 146430) 704 := by decide +kernel
theorem direct_check_10_31 : directPieceWith K28FastLiteral.rowCode weights 10 34707 35993 r10_31 (0, 38583) 704 := by decide +kernel
end Elkies28.K28FourData
