import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_6_56 : directPieceWith K28FastLiteral.rowCode weights 6 69253 70790 r6_56 (35928, 402148) 704 := by decide +kernel
theorem direct_check_6_57 : directPieceWith K28FastLiteral.rowCode weights 6 70790 72258 r6_57 (814129, 162744) 704 := by decide +kernel
theorem direct_check_6_58 : directPieceWith K28FastLiteral.rowCode weights 6 72258 73788 r6_58 (805649, 288797) 704 := by decide +kernel
theorem direct_check_6_59 : directPieceWith K28FastLiteral.rowCode weights 6 73788 75352 r6_59 (147720, 589547) 704 := by decide +kernel
theorem direct_check_6_60 : directPieceWith K28FastLiteral.rowCode weights 6 75352 76848 r6_60 (363455, 341534) 704 := by decide +kernel
theorem direct_check_6_61 : directPieceWith K28FastLiteral.rowCode weights 6 76848 78355 r6_61 (606020, 773921) 704 := by decide +kernel
theorem direct_check_6_62 : directPieceWith K28FastLiteral.rowCode weights 6 78355 79931 r6_62 (785488, 1017024) 704 := by decide +kernel
theorem direct_check_6_63 : directPieceWith K28FastLiteral.rowCode weights 6 79931 81429 r6_63 (828774, 22458) 704 := by decide +kernel
end Elkies28.K28FourData
