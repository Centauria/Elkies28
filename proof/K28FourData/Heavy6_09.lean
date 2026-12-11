import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_6_72 : directPieceWith K28FastLiteral.rowCode weights 6 94240 95893 r6_72 (180956, 613133) 704 := by decide +kernel
theorem direct_check_6_73 : directPieceWith K28FastLiteral.rowCode weights 6 95893 97610 r6_73 (760227, 866606) 704 := by decide +kernel
theorem direct_check_6_74 : directPieceWith K28FastLiteral.rowCode weights 6 97610 99273 r6_74 (175514, 249866) 704 := by decide +kernel
theorem direct_check_6_75 : directPieceWith K28FastLiteral.rowCode weights 6 99273 101002 r6_75 (1008058, 614160) 704 := by decide +kernel
theorem direct_check_6_76 : directPieceWith K28FastLiteral.rowCode weights 6 101002 102682 r6_76 (613876, 388512) 704 := by decide +kernel
theorem direct_check_6_77 : directPieceWith K28FastLiteral.rowCode weights 6 102682 104395 r6_77 (369852, 580671) 704 := by decide +kernel
theorem direct_check_6_78 : directPieceWith K28FastLiteral.rowCode weights 6 104395 106127 r6_78 (58519, 347058) 704 := by decide +kernel
theorem direct_check_6_79 : directPieceWith K28FastLiteral.rowCode weights 6 106127 107889 r6_79 (903650, 158329) 704 := by decide +kernel
end Elkies28.K28FourData
