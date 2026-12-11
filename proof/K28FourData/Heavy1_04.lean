import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_1_32 : directPieceWith K28FastLiteral.rowCode weights 1 35993 37243 r1_32 (587977, 162988) 704 := by decide +kernel
theorem direct_check_1_33 : directPieceWith K28FastLiteral.rowCode weights 1 37243 38511 r1_33 (262215, 577805) 704 := by decide +kernel
theorem direct_check_1_34 : directPieceWith K28FastLiteral.rowCode weights 1 38511 39811 r1_34 (485858, 275975) 704 := by decide +kernel
theorem direct_check_1_35 : directPieceWith K28FastLiteral.rowCode weights 1 39811 41168 r1_35 (191735, 995062) 704 := by decide +kernel
theorem direct_check_1_36 : directPieceWith K28FastLiteral.rowCode weights 1 41168 42427 r1_36 (73476, 19257) 704 := by decide +kernel
theorem direct_check_1_37 : directPieceWith K28FastLiteral.rowCode weights 1 42427 43709 r1_37 (389289, 1002797) 704 := by decide +kernel
theorem direct_check_1_38 : directPieceWith K28FastLiteral.rowCode weights 1 43709 45097 r1_38 (996982, 743514) 704 := by decide +kernel
theorem direct_check_1_39 : directPieceWith K28FastLiteral.rowCode weights 1 45097 46431 r1_39 (321229, 38541) 704 := by decide +kernel
end Elkies28.K28FourData
