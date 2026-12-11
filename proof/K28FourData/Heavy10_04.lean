import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_10_32 : directPieceWith K28FastLiteral.rowCode weights 10 35993 37243 r10_32 (0, 941418) 704 := by decide +kernel
theorem direct_check_10_33 : directPieceWith K28FastLiteral.rowCode weights 10 37243 38511 r10_33 (0, 62655) 704 := by decide +kernel
theorem direct_check_10_34 : directPieceWith K28FastLiteral.rowCode weights 10 38511 39811 r10_34 (0, 793358) 704 := by decide +kernel
theorem direct_check_10_35 : directPieceWith K28FastLiteral.rowCode weights 10 39811 41168 r10_35 (0, 297787) 704 := by decide +kernel
theorem direct_check_10_36 : directPieceWith K28FastLiteral.rowCode weights 10 41168 42427 r10_36 (0, 41764) 704 := by decide +kernel
theorem direct_check_10_37 : directPieceWith K28FastLiteral.rowCode weights 10 42427 43709 r10_37 (0, 108767) 704 := by decide +kernel
theorem direct_check_10_38 : directPieceWith K28FastLiteral.rowCode weights 10 43709 45097 r10_38 (0, 232030) 704 := by decide +kernel
theorem direct_check_10_39 : directPieceWith K28FastLiteral.rowCode weights 10 45097 46431 r10_39 (0, 917646) 704 := by decide +kernel
end Elkies28.K28FourData
