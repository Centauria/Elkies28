import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_12_88 : directPieceWith K28FastLiteral.rowCode weights 12 121998 123803 r12_88 (0, 254900) 704 := by decide +kernel
theorem direct_check_12_89 : directPieceWith K28FastLiteral.rowCode weights 12 123803 125718 r12_89 (0, 846145) 704 := by decide +kernel
theorem direct_check_12_90 : directPieceWith K28FastLiteral.rowCode weights 12 125718 127556 r12_90 (0, 674422) 704 := by decide +kernel
theorem direct_check_12_91 : directPieceWith K28FastLiteral.rowCode weights 12 127556 129368 r12_91 (0, 62084) 704 := by decide +kernel
theorem direct_check_12_92 : directPieceWith K28FastLiteral.rowCode weights 12 129368 131307 r12_92 (0, 490673) 704 := by decide +kernel
theorem direct_check_12_93 : directPieceWith K28FastLiteral.rowCode weights 12 131307 133171 r12_93 (0, 697597) 704 := by decide +kernel
theorem direct_check_12_94 : directPieceWith K28FastLiteral.rowCode weights 12 133171 149155 r12_94 (0, 1004026) 192 := by decide +kernel
end Elkies28.K28FourData
