import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_10_72 : directPieceWith K28FastLiteral.rowCode weights 10 94240 95893 r10_72 (0, 497237) 704 := by decide +kernel
theorem direct_check_10_73 : directPieceWith K28FastLiteral.rowCode weights 10 95893 97610 r10_73 (0, 439558) 704 := by decide +kernel
theorem direct_check_10_74 : directPieceWith K28FastLiteral.rowCode weights 10 97610 99273 r10_74 (0, 930854) 704 := by decide +kernel
theorem direct_check_10_75 : directPieceWith K28FastLiteral.rowCode weights 10 99273 101002 r10_75 (0, 966087) 704 := by decide +kernel
theorem direct_check_10_76 : directPieceWith K28FastLiteral.rowCode weights 10 101002 102682 r10_76 (0, 761544) 704 := by decide +kernel
theorem direct_check_10_77 : directPieceWith K28FastLiteral.rowCode weights 10 102682 104395 r10_77 (0, 751383) 704 := by decide +kernel
theorem direct_check_10_78 : directPieceWith K28FastLiteral.rowCode weights 10 104395 106127 r10_78 (0, 361505) 704 := by decide +kernel
theorem direct_check_10_79 : directPieceWith K28FastLiteral.rowCode weights 10 106127 107889 r10_79 (0, 639716) 704 := by decide +kernel
end Elkies28.K28FourData
