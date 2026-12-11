import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_10_56 : directPieceWith K28FastLiteral.rowCode weights 10 69253 70790 r10_56 (0, 955057) 704 := by decide +kernel
theorem direct_check_10_57 : directPieceWith K28FastLiteral.rowCode weights 10 70790 72258 r10_57 (0, 1023053) 704 := by decide +kernel
theorem direct_check_10_58 : directPieceWith K28FastLiteral.rowCode weights 10 72258 73788 r10_58 (0, 817566) 704 := by decide +kernel
theorem direct_check_10_59 : directPieceWith K28FastLiteral.rowCode weights 10 73788 75352 r10_59 (0, 552184) 704 := by decide +kernel
theorem direct_check_10_60 : directPieceWith K28FastLiteral.rowCode weights 10 75352 76848 r10_60 (0, 10913) 704 := by decide +kernel
theorem direct_check_10_61 : directPieceWith K28FastLiteral.rowCode weights 10 76848 78355 r10_61 (0, 114454) 704 := by decide +kernel
theorem direct_check_10_62 : directPieceWith K28FastLiteral.rowCode weights 10 78355 79931 r10_62 (0, 703065) 704 := by decide +kernel
theorem direct_check_10_63 : directPieceWith K28FastLiteral.rowCode weights 10 79931 81429 r10_63 (0, 170663) 704 := by decide +kernel
end Elkies28.K28FourData
