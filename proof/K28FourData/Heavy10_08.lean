import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_10_64 : directPieceWith K28FastLiteral.rowCode weights 10 81429 83067 r10_64 (0, 119243) 704 := by decide +kernel
theorem direct_check_10_65 : directPieceWith K28FastLiteral.rowCode weights 10 83067 84622 r10_65 (0, 79852) 704 := by decide +kernel
theorem direct_check_10_66 : directPieceWith K28FastLiteral.rowCode weights 10 84622 86249 r10_66 (0, 1020133) 704 := by decide +kernel
theorem direct_check_10_67 : directPieceWith K28FastLiteral.rowCode weights 10 86249 87845 r10_67 (0, 241521) 704 := by decide +kernel
theorem direct_check_10_68 : directPieceWith K28FastLiteral.rowCode weights 10 87845 89386 r10_68 (0, 536971) 704 := by decide +kernel
theorem direct_check_10_69 : directPieceWith K28FastLiteral.rowCode weights 10 89386 90999 r10_69 (0, 528527) 704 := by decide +kernel
theorem direct_check_10_70 : directPieceWith K28FastLiteral.rowCode weights 10 90999 92650 r10_70 (0, 623000) 704 := by decide +kernel
theorem direct_check_10_71 : directPieceWith K28FastLiteral.rowCode weights 10 92650 94240 r10_71 (0, 460222) 704 := by decide +kernel
end Elkies28.K28FourData
