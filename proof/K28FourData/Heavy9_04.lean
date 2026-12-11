-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d9_32 : directPieceWith K28FastLiteral.rowCode weights 9 35993 37243 r9_32 (941418, 706757) 704 := by decide +kernel
theorem d9_33 : directPieceWith K28FastLiteral.rowCode weights 9 37243 38511 r9_33 (62655, 337595) 704 := by decide +kernel
theorem d9_34 : directPieceWith K28FastLiteral.rowCode weights 9 38511 39811 r9_34 (793358, 407525) 704 := by decide +kernel
theorem d9_35 : directPieceWith K28FastLiteral.rowCode weights 9 39811 41168 r9_35 (297787, 903111) 704 := by decide +kernel
theorem d9_36 : directPieceWith K28FastLiteral.rowCode weights 9 41168 42427 r9_36 (41764, 609194) 704 := by decide +kernel
theorem d9_37 : directPieceWith K28FastLiteral.rowCode weights 9 42427 43709 r9_37 (108767, 996800) 704 := by decide +kernel
theorem d9_38 : directPieceWith K28FastLiteral.rowCode weights 9 43709 45097 r9_38 (232030, 900263) 704 := by decide +kernel
theorem d9_39 : directPieceWith K28FastLiteral.rowCode weights 9 45097 46431 r9_39 (917646, 584605) 704 := by decide +kernel
end Elkies28.K28FourData
