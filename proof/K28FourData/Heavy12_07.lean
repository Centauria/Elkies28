import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_12_56 : directPieceWith K28FastLiteral.rowCode weights 12 69253 70790 r12_56 (0, 955057) 704 := by decide +kernel
theorem direct_check_12_57 : directPieceWith K28FastLiteral.rowCode weights 12 70790 72258 r12_57 (0, 1023053) 704 := by decide +kernel
theorem direct_check_12_58 : directPieceWith K28FastLiteral.rowCode weights 12 72258 73788 r12_58 (0, 817566) 704 := by decide +kernel
theorem direct_check_12_59 : directPieceWith K28FastLiteral.rowCode weights 12 73788 75352 r12_59 (0, 552184) 704 := by decide +kernel
theorem direct_check_12_60 : directPieceWith K28FastLiteral.rowCode weights 12 75352 76848 r12_60 (0, 10913) 704 := by decide +kernel
theorem direct_check_12_61 : directPieceWith K28FastLiteral.rowCode weights 12 76848 78355 r12_61 (0, 114454) 704 := by decide +kernel
theorem direct_check_12_62 : directPieceWith K28FastLiteral.rowCode weights 12 78355 79931 r12_62 (0, 703065) 704 := by decide +kernel
theorem direct_check_12_63 : directPieceWith K28FastLiteral.rowCode weights 12 79931 81429 r12_63 (0, 170663) 704 := by decide +kernel
end Elkies28.K28FourData
