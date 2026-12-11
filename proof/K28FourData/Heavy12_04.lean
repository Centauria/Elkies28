import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_12_32 : directPieceWith K28FastLiteral.rowCode weights 12 35993 37243 r12_32 (0, 941418) 704 := by decide +kernel
theorem direct_check_12_33 : directPieceWith K28FastLiteral.rowCode weights 12 37243 38511 r12_33 (0, 62655) 704 := by decide +kernel
theorem direct_check_12_34 : directPieceWith K28FastLiteral.rowCode weights 12 38511 39811 r12_34 (0, 793358) 704 := by decide +kernel
theorem direct_check_12_35 : directPieceWith K28FastLiteral.rowCode weights 12 39811 41168 r12_35 (0, 297787) 704 := by decide +kernel
theorem direct_check_12_36 : directPieceWith K28FastLiteral.rowCode weights 12 41168 42427 r12_36 (0, 41764) 704 := by decide +kernel
theorem direct_check_12_37 : directPieceWith K28FastLiteral.rowCode weights 12 42427 43709 r12_37 (0, 108767) 704 := by decide +kernel
theorem direct_check_12_38 : directPieceWith K28FastLiteral.rowCode weights 12 43709 45097 r12_38 (0, 232030) 704 := by decide +kernel
theorem direct_check_12_39 : directPieceWith K28FastLiteral.rowCode weights 12 45097 46431 r12_39 (0, 917646) 704 := by decide +kernel
end Elkies28.K28FourData
