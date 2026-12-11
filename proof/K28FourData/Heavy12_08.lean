import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_12_64 : directPieceWith K28FastLiteral.rowCode weights 12 81429 83067 r12_64 (0, 119243) 704 := by decide +kernel
theorem direct_check_12_65 : directPieceWith K28FastLiteral.rowCode weights 12 83067 84622 r12_65 (0, 79852) 704 := by decide +kernel
theorem direct_check_12_66 : directPieceWith K28FastLiteral.rowCode weights 12 84622 86249 r12_66 (0, 1020133) 704 := by decide +kernel
theorem direct_check_12_67 : directPieceWith K28FastLiteral.rowCode weights 12 86249 87845 r12_67 (0, 241521) 704 := by decide +kernel
theorem direct_check_12_68 : directPieceWith K28FastLiteral.rowCode weights 12 87845 89386 r12_68 (0, 536971) 704 := by decide +kernel
theorem direct_check_12_69 : directPieceWith K28FastLiteral.rowCode weights 12 89386 90999 r12_69 (0, 528527) 704 := by decide +kernel
theorem direct_check_12_70 : directPieceWith K28FastLiteral.rowCode weights 12 90999 92650 r12_70 (0, 623000) 704 := by decide +kernel
theorem direct_check_12_71 : directPieceWith K28FastLiteral.rowCode weights 12 92650 94240 r12_71 (0, 460222) 704 := by decide +kernel
end Elkies28.K28FourData
