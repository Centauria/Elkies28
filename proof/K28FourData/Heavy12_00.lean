import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_12_0 : directPieceWith K28FastLiteral.rowCode weights 12 0 971 r12_0 (0, 937032) 704 := by decide +kernel
theorem direct_check_12_1 : directPieceWith K28FastLiteral.rowCode weights 12 971 1936 r12_1 (0, 818662) 704 := by decide +kernel
theorem direct_check_12_2 : directPieceWith K28FastLiteral.rowCode weights 12 1936 2925 r12_2 (0, 166002) 704 := by decide +kernel
theorem direct_check_12_3 : directPieceWith K28FastLiteral.rowCode weights 12 2925 3907 r12_3 (0, 605662) 704 := by decide +kernel
theorem direct_check_12_4 : directPieceWith K28FastLiteral.rowCode weights 12 3907 4929 r12_4 (0, 647881) 704 := by decide +kernel
theorem direct_check_12_5 : directPieceWith K28FastLiteral.rowCode weights 12 4929 5952 r12_5 (0, 285665) 704 := by decide +kernel
theorem direct_check_12_6 : directPieceWith K28FastLiteral.rowCode weights 12 5952 7004 r12_6 (0, 666361) 704 := by decide +kernel
theorem direct_check_12_7 : directPieceWith K28FastLiteral.rowCode weights 12 7004 8017 r12_7 (0, 778784) 704 := by decide +kernel
end Elkies28.K28FourData
