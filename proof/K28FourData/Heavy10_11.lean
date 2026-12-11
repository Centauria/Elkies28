import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_10_88 : directPieceWith K28FastLiteral.rowCode weights 10 121998 123803 r10_88 (0, 254900) 704 := by decide +kernel
theorem direct_check_10_89 : directPieceWith K28FastLiteral.rowCode weights 10 123803 125718 r10_89 (0, 846145) 704 := by decide +kernel
theorem direct_check_10_90 : directPieceWith K28FastLiteral.rowCode weights 10 125718 127556 r10_90 (0, 674422) 704 := by decide +kernel
theorem direct_check_10_91 : directPieceWith K28FastLiteral.rowCode weights 10 127556 129368 r10_91 (0, 62084) 704 := by decide +kernel
theorem direct_check_10_92 : directPieceWith K28FastLiteral.rowCode weights 10 129368 131307 r10_92 (0, 490673) 704 := by decide +kernel
theorem direct_check_10_93 : directPieceWith K28FastLiteral.rowCode weights 10 131307 133171 r10_93 (0, 697597) 704 := by decide +kernel
theorem direct_check_10_94 : directPieceWith K28FastLiteral.rowCode weights 10 133171 149155 r10_94 (0, 1004026) 192 := by decide +kernel
end Elkies28.K28FourData
