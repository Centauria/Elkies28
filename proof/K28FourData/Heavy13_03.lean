-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_13_24 : directPieceWith K28FastLiteral.rowCode weights 13 26039 27228 r13_24 (1025291, 82653) 704 := by decide +kernel
theorem direct_check_13_25 : directPieceWith K28FastLiteral.rowCode weights 13 27228 28458 r13_25 (16376, 364735) 704 := by decide +kernel
theorem direct_check_13_26 : directPieceWith K28FastLiteral.rowCode weights 13 28458 29637 r13_26 (633705, 408279) 704 := by decide +kernel
theorem direct_check_13_27 : directPieceWith K28FastLiteral.rowCode weights 13 29637 30894 r13_27 (40969, 132465) 704 := by decide +kernel
theorem direct_check_13_28 : directPieceWith K28FastLiteral.rowCode weights 13 30894 32174 r13_28 (106761, 1027620) 704 := by decide +kernel
theorem direct_check_13_29 : directPieceWith K28FastLiteral.rowCode weights 13 32174 33471 r13_29 (637320, 800506) 704 := by decide +kernel
theorem direct_check_13_30 : directPieceWith K28FastLiteral.rowCode weights 13 33471 34707 r13_30 (146430, 6306) 704 := by decide +kernel
theorem direct_check_13_31 : directPieceWith K28FastLiteral.rowCode weights 13 34707 35993 r13_31 (38583, 329406) 704 := by decide +kernel
end Elkies28.K28FourData
