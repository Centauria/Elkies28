-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d9_88 : directPieceWith K28FastLiteral.rowCode weights 9 121998 123803 r9_88 (254900, 780980) 704 := by decide +kernel
theorem d9_89 : directPieceWith K28FastLiteral.rowCode weights 9 123803 125718 r9_89 (846145, 192933) 704 := by decide +kernel
theorem d9_90 : directPieceWith K28FastLiteral.rowCode weights 9 125718 127556 r9_90 (674422, 841753) 704 := by decide +kernel
theorem d9_91 : directPieceWith K28FastLiteral.rowCode weights 9 127556 129368 r9_91 (62084, 1033432) 704 := by decide +kernel
theorem d9_92 : directPieceWith K28FastLiteral.rowCode weights 9 129368 131307 r9_92 (490673, 163845) 704 := by decide +kernel
theorem d9_93 : directPieceWith K28FastLiteral.rowCode weights 9 131307 133171 r9_93 (697597, 979597) 704 := by decide +kernel
theorem d9_94 : directPieceWith K28FastLiteral.rowCode weights 9 133171 149155 r9_94 (1004026, 170142) 192 := by decide +kernel
end Elkies28.K28FourData
