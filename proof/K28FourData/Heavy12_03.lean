import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_12_24 : directPieceWith K28FastLiteral.rowCode weights 12 26039 27228 r12_24 (0, 1025291) 704 := by decide +kernel
theorem direct_check_12_25 : directPieceWith K28FastLiteral.rowCode weights 12 27228 28458 r12_25 (0, 16376) 704 := by decide +kernel
theorem direct_check_12_26 : directPieceWith K28FastLiteral.rowCode weights 12 28458 29637 r12_26 (0, 633705) 704 := by decide +kernel
theorem direct_check_12_27 : directPieceWith K28FastLiteral.rowCode weights 12 29637 30894 r12_27 (0, 40969) 704 := by decide +kernel
theorem direct_check_12_28 : directPieceWith K28FastLiteral.rowCode weights 12 30894 32174 r12_28 (0, 106761) 704 := by decide +kernel
theorem direct_check_12_29 : directPieceWith K28FastLiteral.rowCode weights 12 32174 33471 r12_29 (0, 637320) 704 := by decide +kernel
theorem direct_check_12_30 : directPieceWith K28FastLiteral.rowCode weights 12 33471 34707 r12_30 (0, 146430) 704 := by decide +kernel
theorem direct_check_12_31 : directPieceWith K28FastLiteral.rowCode weights 12 34707 35993 r12_31 (0, 38583) 704 := by decide +kernel
end Elkies28.K28FourData
