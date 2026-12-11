-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d8_32 : directPieceWith K28FastLiteral.rowCode weights 8 35993 37243 r8_32 (0, 941418) 704 := by decide +kernel
theorem d8_33 : directPieceWith K28FastLiteral.rowCode weights 8 37243 38511 r8_33 (0, 62655) 704 := by decide +kernel
theorem d8_34 : directPieceWith K28FastLiteral.rowCode weights 8 38511 39811 r8_34 (0, 793358) 704 := by decide +kernel
theorem d8_35 : directPieceWith K28FastLiteral.rowCode weights 8 39811 41168 r8_35 (0, 297787) 704 := by decide +kernel
theorem d8_36 : directPieceWith K28FastLiteral.rowCode weights 8 41168 42427 r8_36 (0, 41764) 704 := by decide +kernel
theorem d8_37 : directPieceWith K28FastLiteral.rowCode weights 8 42427 43709 r8_37 (0, 108767) 704 := by decide +kernel
theorem d8_38 : directPieceWith K28FastLiteral.rowCode weights 8 43709 45097 r8_38 (0, 232030) 704 := by decide +kernel
theorem d8_39 : directPieceWith K28FastLiteral.rowCode weights 8 45097 46431 r8_39 (0, 917646) 704 := by decide +kernel
end Elkies28.K28FourData
