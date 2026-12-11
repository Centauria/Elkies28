import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_1_64 : directPieceWith K28FastLiteral.rowCode weights 1 81429 83067 r1_64 (327412, 70616) 704 := by decide +kernel
theorem direct_check_1_65 : directPieceWith K28FastLiteral.rowCode weights 1 83067 84622 r1_65 (334857, 1005110) 704 := by decide +kernel
theorem direct_check_1_66 : directPieceWith K28FastLiteral.rowCode weights 1 84622 86249 r1_66 (626758, 743417) 704 := by decide +kernel
theorem direct_check_1_67 : directPieceWith K28FastLiteral.rowCode weights 1 86249 87845 r1_67 (954926, 672392) 704 := by decide +kernel
theorem direct_check_1_68 : directPieceWith K28FastLiteral.rowCode weights 1 87845 89386 r1_68 (952598, 971616) 704 := by decide +kernel
theorem direct_check_1_69 : directPieceWith K28FastLiteral.rowCode weights 1 89386 90999 r1_69 (553943, 734880) 704 := by decide +kernel
theorem direct_check_1_70 : directPieceWith K28FastLiteral.rowCode weights 1 90999 92650 r1_70 (769575, 697987) 704 := by decide +kernel
theorem direct_check_1_71 : directPieceWith K28FastLiteral.rowCode weights 1 92650 94240 r1_71 (748662, 630228) 704 := by decide +kernel
end Elkies28.K28FourData
