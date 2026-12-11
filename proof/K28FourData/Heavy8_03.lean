-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d8_24 : directPieceWith K28FastLiteral.rowCode weights 8 26039 27228 r8_24 (0, 1025291) 704 := by decide +kernel
theorem d8_25 : directPieceWith K28FastLiteral.rowCode weights 8 27228 28458 r8_25 (0, 16376) 704 := by decide +kernel
theorem d8_26 : directPieceWith K28FastLiteral.rowCode weights 8 28458 29637 r8_26 (0, 633705) 704 := by decide +kernel
theorem d8_27 : directPieceWith K28FastLiteral.rowCode weights 8 29637 30894 r8_27 (0, 40969) 704 := by decide +kernel
theorem d8_28 : directPieceWith K28FastLiteral.rowCode weights 8 30894 32174 r8_28 (0, 106761) 704 := by decide +kernel
theorem d8_29 : directPieceWith K28FastLiteral.rowCode weights 8 32174 33471 r8_29 (0, 637320) 704 := by decide +kernel
theorem d8_30 : directPieceWith K28FastLiteral.rowCode weights 8 33471 34707 r8_30 (0, 146430) 704 := by decide +kernel
theorem d8_31 : directPieceWith K28FastLiteral.rowCode weights 8 34707 35993 r8_31 (0, 38583) 704 := by decide +kernel
end Elkies28.K28FourData
