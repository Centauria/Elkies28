-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d9_16 : directPieceWith K28FastLiteral.rowCode weights 9 16698 17843 r9_16 (247543, 151321) 704 := by decide +kernel
theorem d9_17 : directPieceWith K28FastLiteral.rowCode weights 9 17843 18990 r9_17 (689299, 234895) 704 := by decide +kernel
theorem d9_18 : directPieceWith K28FastLiteral.rowCode weights 9 18990 20166 r9_18 (427224, 691557) 704 := by decide +kernel
theorem d9_19 : directPieceWith K28FastLiteral.rowCode weights 9 20166 21312 r9_19 (818356, 948684) 704 := by decide +kernel
theorem d9_20 : directPieceWith K28FastLiteral.rowCode weights 9 21312 22508 r9_20 (670550, 306931) 704 := by decide +kernel
theorem d9_21 : directPieceWith K28FastLiteral.rowCode weights 9 22508 23689 r9_21 (927692, 299661) 704 := by decide +kernel
theorem d9_22 : directPieceWith K28FastLiteral.rowCode weights 9 23689 24877 r9_22 (479595, 440305) 704 := by decide +kernel
theorem d9_23 : directPieceWith K28FastLiteral.rowCode weights 9 24877 26039 r9_23 (750140, 1023639) 704 := by decide +kernel
end Elkies28.K28FourData
