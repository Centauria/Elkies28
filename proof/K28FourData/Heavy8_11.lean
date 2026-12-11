-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d8_88 : directPieceWith K28FastLiteral.rowCode weights 8 121998 123803 r8_88 (0, 254900) 704 := by decide +kernel
theorem d8_89 : directPieceWith K28FastLiteral.rowCode weights 8 123803 125718 r8_89 (0, 846145) 704 := by decide +kernel
theorem d8_90 : directPieceWith K28FastLiteral.rowCode weights 8 125718 127556 r8_90 (0, 674422) 704 := by decide +kernel
theorem d8_91 : directPieceWith K28FastLiteral.rowCode weights 8 127556 129368 r8_91 (0, 62084) 704 := by decide +kernel
theorem d8_92 : directPieceWith K28FastLiteral.rowCode weights 8 129368 131307 r8_92 (0, 490673) 704 := by decide +kernel
theorem d8_93 : directPieceWith K28FastLiteral.rowCode weights 8 131307 133171 r8_93 (0, 697597) 704 := by decide +kernel
theorem d8_94 : directPieceWith K28FastLiteral.rowCode weights 8 133171 149155 r8_94 (0, 1004026) 192 := by decide +kernel
end Elkies28.K28FourData
