-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d9_24 : directPieceWith K28FastLiteral.rowCode weights 9 26039 27228 r9_24 (1025291, 82653) 704 := by decide +kernel
theorem d9_25 : directPieceWith K28FastLiteral.rowCode weights 9 27228 28458 r9_25 (16376, 364735) 704 := by decide +kernel
theorem d9_26 : directPieceWith K28FastLiteral.rowCode weights 9 28458 29637 r9_26 (633705, 408279) 704 := by decide +kernel
theorem d9_27 : directPieceWith K28FastLiteral.rowCode weights 9 29637 30894 r9_27 (40969, 132465) 704 := by decide +kernel
theorem d9_28 : directPieceWith K28FastLiteral.rowCode weights 9 30894 32174 r9_28 (106761, 1027620) 704 := by decide +kernel
theorem d9_29 : directPieceWith K28FastLiteral.rowCode weights 9 32174 33471 r9_29 (637320, 800506) 704 := by decide +kernel
theorem d9_30 : directPieceWith K28FastLiteral.rowCode weights 9 33471 34707 r9_30 (146430, 6306) 704 := by decide +kernel
theorem d9_31 : directPieceWith K28FastLiteral.rowCode weights 9 34707 35993 r9_31 (38583, 329406) 704 := by decide +kernel
end Elkies28.K28FourData
