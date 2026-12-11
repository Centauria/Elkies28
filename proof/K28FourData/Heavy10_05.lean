import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_10_40 : directPieceWith K28FastLiteral.rowCode weights 10 46431 47790 r10_40 (0, 709124) 704 := by decide +kernel
theorem direct_check_10_41 : directPieceWith K28FastLiteral.rowCode weights 10 47790 49151 r10_41 (0, 239194) 704 := by decide +kernel
theorem direct_check_10_42 : directPieceWith K28FastLiteral.rowCode weights 10 49151 50495 r10_42 (0, 110295) 704 := by decide +kernel
theorem direct_check_10_43 : directPieceWith K28FastLiteral.rowCode weights 10 50495 51881 r10_43 (0, 109635) 704 := by decide +kernel
theorem direct_check_10_44 : directPieceWith K28FastLiteral.rowCode weights 10 51881 53230 r10_44 (0, 663566) 704 := by decide +kernel
theorem direct_check_10_45 : directPieceWith K28FastLiteral.rowCode weights 10 53230 54659 r10_45 (0, 1001880) 704 := by decide +kernel
theorem direct_check_10_46 : directPieceWith K28FastLiteral.rowCode weights 10 54659 56023 r10_46 (0, 803848) 704 := by decide +kernel
theorem direct_check_10_47 : directPieceWith K28FastLiteral.rowCode weights 10 56023 57473 r10_47 (0, 488470) 704 := by decide +kernel
end Elkies28.K28FourData
