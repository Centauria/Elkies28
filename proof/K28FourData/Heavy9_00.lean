-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d9_0 : directPieceWith K28FastLiteral.rowCode weights 9 0 971 r9_0 (937032, 519296) 704 := by decide +kernel
theorem d9_1 : directPieceWith K28FastLiteral.rowCode weights 9 971 1936 r9_1 (818662, 207627) 704 := by decide +kernel
theorem d9_2 : directPieceWith K28FastLiteral.rowCode weights 9 1936 2925 r9_2 (166002, 608217) 704 := by decide +kernel
theorem d9_3 : directPieceWith K28FastLiteral.rowCode weights 9 2925 3907 r9_3 (605662, 591981) 704 := by decide +kernel
theorem d9_4 : directPieceWith K28FastLiteral.rowCode weights 9 3907 4929 r9_4 (647881, 587460) 704 := by decide +kernel
theorem d9_5 : directPieceWith K28FastLiteral.rowCode weights 9 4929 5952 r9_5 (285665, 565532) 704 := by decide +kernel
theorem d9_6 : directPieceWith K28FastLiteral.rowCode weights 9 5952 7004 r9_6 (666361, 803002) 704 := by decide +kernel
theorem d9_7 : directPieceWith K28FastLiteral.rowCode weights 9 7004 8017 r9_7 (778784, 745812) 704 := by decide +kernel
end Elkies28.K28FourData
