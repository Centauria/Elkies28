-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_13_0 : directPieceWith K28FastLiteral.rowCode weights 13 0 971 r13_0 (937032, 519296) 704 := by decide +kernel
theorem direct_check_13_1 : directPieceWith K28FastLiteral.rowCode weights 13 971 1936 r13_1 (818662, 207627) 704 := by decide +kernel
theorem direct_check_13_2 : directPieceWith K28FastLiteral.rowCode weights 13 1936 2925 r13_2 (166002, 608217) 704 := by decide +kernel
theorem direct_check_13_3 : directPieceWith K28FastLiteral.rowCode weights 13 2925 3907 r13_3 (605662, 591981) 704 := by decide +kernel
theorem direct_check_13_4 : directPieceWith K28FastLiteral.rowCode weights 13 3907 4929 r13_4 (647881, 587460) 704 := by decide +kernel
theorem direct_check_13_5 : directPieceWith K28FastLiteral.rowCode weights 13 4929 5952 r13_5 (285665, 565532) 704 := by decide +kernel
theorem direct_check_13_6 : directPieceWith K28FastLiteral.rowCode weights 13 5952 7004 r13_6 (666361, 803002) 704 := by decide +kernel
theorem direct_check_13_7 : directPieceWith K28FastLiteral.rowCode weights 13 7004 8017 r13_7 (778784, 745812) 704 := by decide +kernel
end Elkies28.K28FourData
