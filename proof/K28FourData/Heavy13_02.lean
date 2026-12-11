-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_13_16 : directPieceWith K28FastLiteral.rowCode weights 13 16698 17843 r13_16 (247543, 151321) 704 := by decide +kernel
theorem direct_check_13_17 : directPieceWith K28FastLiteral.rowCode weights 13 17843 18990 r13_17 (689299, 234895) 704 := by decide +kernel
theorem direct_check_13_18 : directPieceWith K28FastLiteral.rowCode weights 13 18990 20166 r13_18 (427224, 691557) 704 := by decide +kernel
theorem direct_check_13_19 : directPieceWith K28FastLiteral.rowCode weights 13 20166 21312 r13_19 (818356, 948684) 704 := by decide +kernel
theorem direct_check_13_20 : directPieceWith K28FastLiteral.rowCode weights 13 21312 22508 r13_20 (670550, 306931) 704 := by decide +kernel
theorem direct_check_13_21 : directPieceWith K28FastLiteral.rowCode weights 13 22508 23689 r13_21 (927692, 299661) 704 := by decide +kernel
theorem direct_check_13_22 : directPieceWith K28FastLiteral.rowCode weights 13 23689 24877 r13_22 (479595, 440305) 704 := by decide +kernel
theorem direct_check_13_23 : directPieceWith K28FastLiteral.rowCode weights 13 24877 26039 r13_23 (750140, 1023639) 704 := by decide +kernel
end Elkies28.K28FourData
