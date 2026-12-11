import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_6_88 : directPieceWith K28FastLiteral.rowCode weights 6 121998 123803 r6_88 (951394, 458643) 704 := by decide +kernel
theorem direct_check_6_89 : directPieceWith K28FastLiteral.rowCode weights 6 123803 125718 r6_89 (577349, 961516) 704 := by decide +kernel
theorem direct_check_6_90 : directPieceWith K28FastLiteral.rowCode weights 6 125718 127556 r6_90 (780822, 1040219) 704 := by decide +kernel
theorem direct_check_6_91 : directPieceWith K28FastLiteral.rowCode weights 6 127556 129368 r6_91 (580507, 704113) 704 := by decide +kernel
theorem direct_check_6_92 : directPieceWith K28FastLiteral.rowCode weights 6 129368 131307 r6_92 (476591, 305241) 704 := by decide +kernel
theorem direct_check_6_93 : directPieceWith K28FastLiteral.rowCode weights 6 131307 133171 r6_93 (616699, 33836) 704 := by decide +kernel
theorem direct_check_6_94 : directPieceWith K28FastLiteral.rowCode weights 6 133171 149155 r6_94 (503823, 546036) 193 := by decide +kernel
end Elkies28.K28FourData
