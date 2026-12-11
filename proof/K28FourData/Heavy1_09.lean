import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_1_72 : directPieceWith K28FastLiteral.rowCode weights 1 94240 95893 r1_72 (893571, 661229) 704 := by decide +kernel
theorem direct_check_1_73 : directPieceWith K28FastLiteral.rowCode weights 1 95893 97610 r1_73 (669878, 265278) 704 := by decide +kernel
theorem direct_check_1_74 : directPieceWith K28FastLiteral.rowCode weights 1 97610 99273 r1_74 (899131, 820691) 704 := by decide +kernel
theorem direct_check_1_75 : directPieceWith K28FastLiteral.rowCode weights 1 99273 101002 r1_75 (396523, 586144) 704 := by decide +kernel
theorem direct_check_1_76 : directPieceWith K28FastLiteral.rowCode weights 1 101002 102682 r1_76 (193013, 656982) 704 := by decide +kernel
theorem direct_check_1_77 : directPieceWith K28FastLiteral.rowCode weights 1 102682 104395 r1_77 (1004295, 475691) 704 := by decide +kernel
theorem direct_check_1_78 : directPieceWith K28FastLiteral.rowCode weights 1 104395 106127 r1_78 (982770, 933014) 704 := by decide +kernel
theorem direct_check_1_79 : directPieceWith K28FastLiteral.rowCode weights 1 106127 107889 r1_79 (134778, 462134) 704 := by decide +kernel
end Elkies28.K28FourData
