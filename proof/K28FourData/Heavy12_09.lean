import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_12_72 : directPieceWith K28FastLiteral.rowCode weights 12 94240 95893 r12_72 (0, 497237) 704 := by decide +kernel
theorem direct_check_12_73 : directPieceWith K28FastLiteral.rowCode weights 12 95893 97610 r12_73 (0, 439558) 704 := by decide +kernel
theorem direct_check_12_74 : directPieceWith K28FastLiteral.rowCode weights 12 97610 99273 r12_74 (0, 930854) 704 := by decide +kernel
theorem direct_check_12_75 : directPieceWith K28FastLiteral.rowCode weights 12 99273 101002 r12_75 (0, 966087) 704 := by decide +kernel
theorem direct_check_12_76 : directPieceWith K28FastLiteral.rowCode weights 12 101002 102682 r12_76 (0, 761544) 704 := by decide +kernel
theorem direct_check_12_77 : directPieceWith K28FastLiteral.rowCode weights 12 102682 104395 r12_77 (0, 751383) 704 := by decide +kernel
theorem direct_check_12_78 : directPieceWith K28FastLiteral.rowCode weights 12 104395 106127 r12_78 (0, 361505) 704 := by decide +kernel
theorem direct_check_12_79 : directPieceWith K28FastLiteral.rowCode weights 12 106127 107889 r12_79 (0, 639716) 704 := by decide +kernel
end Elkies28.K28FourData
