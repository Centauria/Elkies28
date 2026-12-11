import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_10_0 : directPieceWith K28FastLiteral.rowCode weights 10 0 971 r10_0 (0, 937032) 704 := by decide +kernel
theorem direct_check_10_1 : directPieceWith K28FastLiteral.rowCode weights 10 971 1936 r10_1 (0, 818662) 704 := by decide +kernel
theorem direct_check_10_2 : directPieceWith K28FastLiteral.rowCode weights 10 1936 2925 r10_2 (0, 166002) 704 := by decide +kernel
theorem direct_check_10_3 : directPieceWith K28FastLiteral.rowCode weights 10 2925 3907 r10_3 (0, 605662) 704 := by decide +kernel
theorem direct_check_10_4 : directPieceWith K28FastLiteral.rowCode weights 10 3907 4929 r10_4 (0, 647881) 704 := by decide +kernel
theorem direct_check_10_5 : directPieceWith K28FastLiteral.rowCode weights 10 4929 5952 r10_5 (0, 285665) 704 := by decide +kernel
theorem direct_check_10_6 : directPieceWith K28FastLiteral.rowCode weights 10 5952 7004 r10_6 (0, 666361) 704 := by decide +kernel
theorem direct_check_10_7 : directPieceWith K28FastLiteral.rowCode weights 10 7004 8017 r10_7 (0, 778784) 704 := by decide +kernel
end Elkies28.K28FourData
