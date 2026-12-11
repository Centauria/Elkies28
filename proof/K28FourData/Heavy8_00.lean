-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d8_0 : directPieceWith K28FastLiteral.rowCode weights 8 0 971 r8_0 (0, 937032) 704 := by decide +kernel
theorem d8_1 : directPieceWith K28FastLiteral.rowCode weights 8 971 1936 r8_1 (0, 818662) 704 := by decide +kernel
theorem d8_2 : directPieceWith K28FastLiteral.rowCode weights 8 1936 2925 r8_2 (0, 166002) 704 := by decide +kernel
theorem d8_3 : directPieceWith K28FastLiteral.rowCode weights 8 2925 3907 r8_3 (0, 605662) 704 := by decide +kernel
theorem d8_4 : directPieceWith K28FastLiteral.rowCode weights 8 3907 4929 r8_4 (0, 647881) 704 := by decide +kernel
theorem d8_5 : directPieceWith K28FastLiteral.rowCode weights 8 4929 5952 r8_5 (0, 285665) 704 := by decide +kernel
theorem d8_6 : directPieceWith K28FastLiteral.rowCode weights 8 5952 7004 r8_6 (0, 666361) 704 := by decide +kernel
theorem d8_7 : directPieceWith K28FastLiteral.rowCode weights 8 7004 8017 r8_7 (0, 778784) 704 := by decide +kernel
end Elkies28.K28FourData
