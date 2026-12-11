-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_13_32 : directPieceWith K28FastLiteral.rowCode weights 13 35993 37243 r13_32 (941418, 706757) 704 := by decide +kernel
theorem direct_check_13_33 : directPieceWith K28FastLiteral.rowCode weights 13 37243 38511 r13_33 (62655, 337595) 704 := by decide +kernel
theorem direct_check_13_34 : directPieceWith K28FastLiteral.rowCode weights 13 38511 39811 r13_34 (793358, 407525) 704 := by decide +kernel
theorem direct_check_13_35 : directPieceWith K28FastLiteral.rowCode weights 13 39811 41168 r13_35 (297787, 903111) 704 := by decide +kernel
theorem direct_check_13_36 : directPieceWith K28FastLiteral.rowCode weights 13 41168 42427 r13_36 (41764, 609194) 704 := by decide +kernel
theorem direct_check_13_37 : directPieceWith K28FastLiteral.rowCode weights 13 42427 43709 r13_37 (108767, 996800) 704 := by decide +kernel
theorem direct_check_13_38 : directPieceWith K28FastLiteral.rowCode weights 13 43709 45097 r13_38 (232030, 900263) 704 := by decide +kernel
theorem direct_check_13_39 : directPieceWith K28FastLiteral.rowCode weights 13 45097 46431 r13_39 (917646, 584605) 704 := by decide +kernel
end Elkies28.K28FourData
