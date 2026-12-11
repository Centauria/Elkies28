-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d8_16 : directPieceWith K28FastLiteral.rowCode weights 8 16698 17843 r8_16 (0, 247543) 704 := by decide +kernel
theorem d8_17 : directPieceWith K28FastLiteral.rowCode weights 8 17843 18990 r8_17 (0, 689299) 704 := by decide +kernel
theorem d8_18 : directPieceWith K28FastLiteral.rowCode weights 8 18990 20166 r8_18 (0, 427224) 704 := by decide +kernel
theorem d8_19 : directPieceWith K28FastLiteral.rowCode weights 8 20166 21312 r8_19 (0, 818356) 704 := by decide +kernel
theorem d8_20 : directPieceWith K28FastLiteral.rowCode weights 8 21312 22508 r8_20 (0, 670550) 704 := by decide +kernel
theorem d8_21 : directPieceWith K28FastLiteral.rowCode weights 8 22508 23689 r8_21 (0, 927692) 704 := by decide +kernel
theorem d8_22 : directPieceWith K28FastLiteral.rowCode weights 8 23689 24877 r8_22 (0, 479595) 704 := by decide +kernel
theorem d8_23 : directPieceWith K28FastLiteral.rowCode weights 8 24877 26039 r8_23 (0, 750140) 704 := by decide +kernel
end Elkies28.K28FourData
