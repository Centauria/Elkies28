import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_1_8 : directPieceWith K28FastLiteral.rowCode weights 1 8017 9090 r1_8 (284234, 223890) 704 := by decide +kernel
theorem direct_check_1_9 : directPieceWith K28FastLiteral.rowCode weights 1 9090 10176 r1_9 (615601, 26186) 704 := by decide +kernel
theorem direct_check_1_10 : directPieceWith K28FastLiteral.rowCode weights 1 10176 11261 r1_10 (280063, 511067) 704 := by decide +kernel
theorem direct_check_1_11 : directPieceWith K28FastLiteral.rowCode weights 1 11261 12334 r1_11 (768425, 91887) 704 := by decide +kernel
theorem direct_check_1_12 : directPieceWith K28FastLiteral.rowCode weights 1 12334 13399 r1_12 (504027, 373020) 704 := by decide +kernel
theorem direct_check_1_13 : directPieceWith K28FastLiteral.rowCode weights 1 13399 14464 r1_13 (779811, 945237) 704 := by decide +kernel
theorem direct_check_1_14 : directPieceWith K28FastLiteral.rowCode weights 1 14464 15574 r1_14 (228070, 313993) 704 := by decide +kernel
theorem direct_check_1_15 : directPieceWith K28FastLiteral.rowCode weights 1 15574 16698 r1_15 (383319, 270024) 704 := by decide +kernel
end Elkies28.K28FourData
