import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_1_88 : directPieceWith K28FastLiteral.rowCode weights 1 121998 123803 r1_88 (301408, 432178) 704 := by decide +kernel
theorem direct_check_1_89 : directPieceWith K28FastLiteral.rowCode weights 1 123803 125718 r1_89 (304806, 575439) 704 := by decide +kernel
theorem direct_check_1_90 : directPieceWith K28FastLiteral.rowCode weights 1 125718 127556 r1_90 (833792, 155806) 704 := by decide +kernel
theorem direct_check_1_91 : directPieceWith K28FastLiteral.rowCode weights 1 127556 129368 r1_91 (1020481, 725771) 704 := by decide +kernel
theorem direct_check_1_92 : directPieceWith K28FastLiteral.rowCode weights 1 129368 131307 r1_92 (1015333, 524560) 704 := by decide +kernel
theorem direct_check_1_93 : directPieceWith K28FastLiteral.rowCode weights 1 131307 133171 r1_93 (443714, 936003) 704 := by decide +kernel
theorem direct_check_1_94 : directPieceWith K28FastLiteral.rowCode weights 1 133171 149155 r1_94 (710343, 1004284) 193 := by decide +kernel
end Elkies28.K28FourData
