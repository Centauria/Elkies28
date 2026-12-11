import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_6_8 : directPieceWith K28FastLiteral.rowCode weights 6 8017 9090 r6_8 (550410, 754735) 704 := by decide +kernel
theorem direct_check_6_9 : directPieceWith K28FastLiteral.rowCode weights 6 9090 10176 r6_9 (885054, 963724) 704 := by decide +kernel
theorem direct_check_6_10 : directPieceWith K28FastLiteral.rowCode weights 6 10176 11261 r6_10 (676661, 593252) 704 := by decide +kernel
theorem direct_check_6_11 : directPieceWith K28FastLiteral.rowCode weights 6 11261 12334 r6_11 (681393, 1346) 704 := by decide +kernel
theorem direct_check_6_12 : directPieceWith K28FastLiteral.rowCode weights 6 12334 13399 r6_12 (278414, 865241) 704 := by decide +kernel
theorem direct_check_6_13 : directPieceWith K28FastLiteral.rowCode weights 6 13399 14464 r6_13 (492336, 758940) 704 := by decide +kernel
theorem direct_check_6_14 : directPieceWith K28FastLiteral.rowCode weights 6 14464 15574 r6_14 (709370, 536086) 704 := by decide +kernel
theorem direct_check_6_15 : directPieceWith K28FastLiteral.rowCode weights 6 15574 16698 r6_15 (302553, 80923) 704 := by decide +kernel
end Elkies28.K28FourData
