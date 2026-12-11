-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_13_88 : directPieceWith K28FastLiteral.rowCode weights 13 121998 123803 r13_88 (254900, 780980) 704 := by decide +kernel
theorem direct_check_13_89 : directPieceWith K28FastLiteral.rowCode weights 13 123803 125718 r13_89 (846145, 192933) 704 := by decide +kernel
theorem direct_check_13_90 : directPieceWith K28FastLiteral.rowCode weights 13 125718 127556 r13_90 (674422, 841753) 704 := by decide +kernel
theorem direct_check_13_91 : directPieceWith K28FastLiteral.rowCode weights 13 127556 129368 r13_91 (62084, 1033432) 704 := by decide +kernel
theorem direct_check_13_92 : directPieceWith K28FastLiteral.rowCode weights 13 129368 131307 r13_92 (490673, 163845) 704 := by decide +kernel
theorem direct_check_13_93 : directPieceWith K28FastLiteral.rowCode weights 13 131307 133171 r13_93 (697597, 979597) 704 := by decide +kernel
theorem direct_check_13_94 : directPieceWith K28FastLiteral.rowCode weights 13 133171 149155 r13_94 (1004026, 170142) 192 := by decide +kernel
end Elkies28.K28FourData
