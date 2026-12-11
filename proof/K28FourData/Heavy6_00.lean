import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_6_0 : directPieceWith K28FastLiteral.rowCode weights 6 0 971 r6_0 (392339, 564569) 704 := by decide +kernel
theorem direct_check_6_1 : directPieceWith K28FastLiteral.rowCode weights 6 971 1936 r6_1 (952644, 313001) 704 := by decide +kernel
theorem direct_check_6_2 : directPieceWith K28FastLiteral.rowCode weights 6 1936 2925 r6_2 (132866, 829662) 704 := by decide +kernel
theorem direct_check_6_3 : directPieceWith K28FastLiteral.rowCode weights 6 2925 3907 r6_3 (477495, 163501) 704 := by decide +kernel
theorem direct_check_6_4 : directPieceWith K28FastLiteral.rowCode weights 6 3907 4929 r6_4 (200723, 800944) 704 := by decide +kernel
theorem direct_check_6_5 : directPieceWith K28FastLiteral.rowCode weights 6 4929 5952 r6_5 (628165, 601046) 704 := by decide +kernel
theorem direct_check_6_6 : directPieceWith K28FastLiteral.rowCode weights 6 5952 7004 r6_6 (401101, 489544) 704 := by decide +kernel
theorem direct_check_6_7 : directPieceWith K28FastLiteral.rowCode weights 6 7004 8017 r6_7 (503534, 90338) 704 := by decide +kernel
end Elkies28.K28FourData
