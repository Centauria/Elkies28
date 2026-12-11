import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_6_32 : directPieceWith K28FastLiteral.rowCode weights 6 35993 37243 r6_32 (605251, 719424) 704 := by decide +kernel
theorem direct_check_6_33 : directPieceWith K28FastLiteral.rowCode weights 6 37243 38511 r6_33 (349403, 1042878) 704 := by decide +kernel
theorem direct_check_6_34 : directPieceWith K28FastLiteral.rowCode weights 6 38511 39811 r6_34 (912255, 62328) 704 := by decide +kernel
theorem direct_check_6_35 : directPieceWith K28FastLiteral.rowCode weights 6 39811 41168 r6_35 (602263, 727528) 704 := by decide +kernel
theorem direct_check_6_36 : directPieceWith K28FastLiteral.rowCode weights 6 41168 42427 r6_36 (802795, 742618) 704 := by decide +kernel
theorem direct_check_6_37 : directPieceWith K28FastLiteral.rowCode weights 6 42427 43709 r6_37 (965730, 640102) 704 := by decide +kernel
theorem direct_check_6_38 : directPieceWith K28FastLiteral.rowCode weights 6 43709 45097 r6_38 (546715, 1013818) 704 := by decide +kernel
theorem direct_check_6_39 : directPieceWith K28FastLiteral.rowCode weights 6 45097 46431 r6_39 (145516, 862715) 704 := by decide +kernel
end Elkies28.K28FourData
